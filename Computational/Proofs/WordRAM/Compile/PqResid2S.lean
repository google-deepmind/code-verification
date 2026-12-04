/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SOK`, `Shp`, `Sat` in the statements)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`PqResid2SzW` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP

/-!
# `PqResid2SzW` from semantic value-range obligations (`PqResid2S`)

Untrusted. This is the two-stage counterpart of `PqResid1S`. `RangeSOKB2` gives one `SOK` per phase
of a two-stage reduction, at these shapes:
* stage-1 epoch shapes `σ1 k` and stage-2 epoch shapes `σ2 k`;
* a pause state shape `σP` and a pause payload shape `πA`;
* input / query / adversary-output / stage-2 input shapes `xA qA bA yA`;
* explicit output bounds: `U1` (stage-1 responses), `Uch` (challenge from `handlePre`), `UcC`
  (challenge from `chDone`), `U2` (stage-2 responses), and `Uo` (final output).

`PqResid2SzW.of_rangeSOKB2` assembles every field of `PqResid2SzW` at the shape reach predicates
`reach1S` / `reach2S` / `reachPS`:
* `fits*` come from the six `SOK`s;
* `reach` (`ReachOK2QY`) comes from the six `SOK`s plus the shape inclusions;
* `env*` / `blob*` are taken on shapes (`Sat … (σ1 k) s`) rather than on the reach predicates;
* `width*`, `Δ*` and `inX` are passed through.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqResid2S

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Ty Env Iface GameCodec TwoStageCostedReduction pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp envSat_cons sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (Shp.snd)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP (PqResid2SzW)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

variable (w : Nat) (A : AnsPred I) in
/-- **Two-stage value-range obligations with explicit output bounds.** -/
structure RangeSOKB2 (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (q₁ q₂ : Nat) (σ1 σ2 : Nat → Shp R.σ) (σP : Shp R.σ) (πA : Shp R.π) (xA : Shp rIn)
    (qA : Shp Cd.Q) (bA : Shp aOut) (yA : Shp rIn2) (U1 : Shp Cd.R) (Uch : Shp ch)
    (UcC : Shp ch) (U2 : Shp Cd.R) (Uo : Shp out) : Prop where
  init : ∃ U, SOK w sEnc A (.cons xA .nil) R.init U ∧ Shp.Le R.σ (Shp.snd U) (σ1 0)
  pre : ∀ k, k < q₁ →
    SOK w sEnc A (.cons (σ1 k) (.cons qA .nil)) R.handlePre
      (show Shp (.sum (.prod Cd.R R.σ) (.prod ch (.prod R.π R.σ))) from
        ((U1, σ1 (k + 1)), (Uch, (πA, σP))))
  cd : ∀ k, k ≤ q₁ → SOK w sEnc A (.cons (σ1 k) (.cons bA .nil)) R.chDone UcC
  cdLe : ∀ k, k ≤ q₁ → Shp.Le R.σ (σ1 k) (σ2 0)
  res : SOK w sEnc A (.cons σP (.cons πA (.cons yA .nil))) R.resume
    (show Shp (.prod Cd.R R.σ) from (U2, σ2 0))
  post : ∀ k, k < q₂ →
    SOK w sEnc A (.cons (σ2 k) (.cons qA .nil)) R.handlePost
      (show Shp (.prod Cd.R R.σ) from (U2, σ2 (k + 1)))
  fin : ∀ k, k ≤ q₂ → SOK w sEnc A (.cons (σ2 k) (.cons bA (.cons yA .nil))) R.finish Uo

/-- Stage-1 shape reach at remaining fuel `n`. -/
@[expose] def reach1S {σ : Ty pqAtomicSig} (q₁ : Nat) (σ1 : Nat → Shp σ) (n : Nat)
    (s : σ.denote) : Prop :=
  Sat sEnc σ (σ1 (q₁ - n)) s

/-- Stage-2 shape reach at remaining fuel `n`. -/
@[expose] def reach2S {σ : Ty pqAtomicSig} (q₂ : Nat) (σ2 : Nat → Shp σ) (n : Nat)
    (s : σ.denote) : Prop :=
  Sat sEnc σ (σ2 (q₂ - n)) s

/-- Pause shape reach. -/
@[expose] def reachPS {σ π : Ty pqAtomicSig} (σP : Shp σ) (πA : Shp π) (pv : π.denote)
    (s : σ.denote) : Prop :=
  Sat sEnc π πA pv ∧ Sat sEnc σ σP s

variable {w : Nat} {A : AnsPred I}

/-- **`ReachOK2QY` from `RangeSOKB2`** at the shape reach predicates. -/
theorem reachOK2QY_of_rangeSOKB2
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out} {q₁ q₂ : Nat}
    {σ1 σ2 : Nat → Shp R.σ} {σP : Shp R.σ} {πA : Shp R.π} {xA : Shp rIn} {qA : Shp Cd.Q}
    {bA : Shp aOut} {yA : Shp rIn2} {U1 : Shp Cd.R} {Uch UcC : Shp ch} {U2 : Shp Cd.R}
    {Uo : Shp out} (hok : RangeSOKB2 w A R q₁ q₂ σ1 σ2 σP πA xA qA bA yA U1 Uch UcC U2 Uo)
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop} {x : rIn.denote}
    (hx : Sat sEnc rIn xA x) (hQ : ∀ t, Q_in t → Sat sEnc Cd.Q qA (Cd.qenc t))
    (hY : ∀ y, YOK y → Sat sEnc rIn2 yA y) :
    ReachOK2QY R A Q_in YOK (reach1S q₁ σ1) (reach2S q₂ σ2) (reachPS σP πA) q₁ q₂ x where
  rInit := by
    intro v hv
    obtain ⟨U, hU, hUo⟩ := hok.init
    have h := ((hU (.cons x .nil) (envSat_cons sEnc hx trivial)).2 v hv).2
    show Sat sEnc R.σ (σ1 (q₁ - q₁)) v.2
    rw [Nat.sub_self]
    exact sat_mono sEnc R.σ _ _ v.2 hUo h
  rPre := by
    intro n s hn hs t ht v hv
    have h := (hok.pre _ (show q₁ - (n + 1) < q₁ by omega) (.cons s (.cons (Cd.qenc t) .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hQ t ht) trivial))).2 v hv
    have e : q₁ - n = q₁ - (n + 1) + 1 := by omega
    rcases v with u | u
    · show Sat sEnc R.σ (σ1 (q₁ - n)) u.2
      rw [e]
      exact h.2
    · exact ⟨h.2.1, h.2.2⟩
  rCD := by
    intro n s hn hs
    show Sat sEnc R.σ (σ2 (q₂ - q₂)) s
    rw [Nat.sub_self]
    exact sat_mono sEnc R.σ _ _ s (hok.cdLe _ (by omega)) hs
  rRes := by
    intro pv s hp y hy v hv
    have h := (hok.res (.cons s (.cons pv (.cons y .nil)))
      (envSat_cons sEnc hp.2 (envSat_cons sEnc hp.1 (envSat_cons sEnc (hY y hy) trivial)))).2 v hv
    show Sat sEnc R.σ (σ2 (q₂ - q₂)) v.2
    rw [Nat.sub_self]
    exact h.2
  rPost := by
    intro n s hn hs t ht v hv
    have h := (hok.post _ (show q₂ - (n + 1) < q₂ by omega) (.cons s (.cons (Cd.qenc t) .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hQ t ht) trivial))).2 v hv
    have e : q₂ - n = q₂ - (n + 1) + 1 := by omega
    show Sat sEnc R.σ (σ2 (q₂ - n)) v.2
    rw [e]
    exact h.2

/-- **Assembly of `PqResid2SzW` from `RangeSOKB2`.** -/
theorem PqResid2SzW.of_rangeSOKB2 {M : RAMMacros} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {ccI ccP ccC ccR ccO ccF : CodecCode pqAtomicSig} {HB xI xP xC xR xO xF Δ : Nat}
    {x : rIn.denote} {q₁ q₂ Wb Kb : Nat}
    (σ1 σ2 : Nat → Shp R.σ) (σP : Shp R.σ) (πA : Shp R.π) (xA : Shp rIn) (qA : Shp Cd.Q)
    (bA : Shp aOut) (yA : Shp rIn2) (U1 : Shp Cd.R) (Uch UcC : Shp ch) (U2 : Shp Cd.R)
    (Uo : Shp out) (hok : RangeSOKB2 w A R q₁ q₂ σ1 σ2 σP πA xA qA bA yA U1 Uch UcC U2 Uo)
    (hx : Sat sEnc rIn xA x) (hQ : ∀ t, Q_in t → Sat sEnc Cd.Q qA (Cd.qenc t))
    (hb : ∀ b : aOut.denote, Sat sEnc aOut bA b) (hY : ∀ y, YOK y → Sat sEnc rIn2 yA y)
    (envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil))
    (envPre : ∀ k (s : R.σ.denote) t, k < q₁ → Sat sEnc R.σ (σ1 k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil)))
    (envCD : ∀ k (s : R.σ.denote) (b : aOut.denote), k ≤ q₁ → Sat sEnc R.σ (σ1 k) s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b .nil)))
    (envRes : ∀ (pv : R.π.denote) (s : R.σ.denote) (y : rIn2.denote), YOK y →
      Sat sEnc R.π πA pv → Sat sEnc R.σ σP s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons pv (.cons y .nil))))
    (envPost : ∀ k (s : R.σ.denote) t, k < q₂ → Sat sEnc R.σ (σ2 k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil)))
    (envFin : ∀ k (s : R.σ.denote) (b : aOut.denote) (y : rIn2.denote), YOK y → k ≤ q₂ →
      Sat sEnc R.σ (σ2 k) s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b (.cons y .nil))))
    (blobInit : rIn.BaseFits Kb x)
    (blobPre : ∀ k (s : R.σ.denote) t, k < q₁ → Sat sEnc R.σ (σ1 k) s → Q_in t →
      R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t))
    (blobCD : ∀ k (s : R.σ.denote) (b : aOut.denote), k ≤ q₁ → Sat sEnc R.σ (σ1 k) s →
      R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b)
    (blobRes : ∀ (pv : R.π.denote) (s : R.σ.denote) (y : rIn2.denote), YOK y →
      Sat sEnc R.π πA pv → Sat sEnc R.σ σP s →
      R.σ.BaseFits Kb s ∧ R.π.BaseFits Kb pv ∧ rIn2.BaseFits Kb y)
    (blobPost : ∀ k (s : R.σ.denote) t, k < q₂ → Sat sEnc R.σ (σ2 k) s → Q_in t →
      R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t))
    (blobFin : ∀ k (s : R.σ.denote) (b : aOut.denote) (y : rIn2.denote), YOK y → k ≤ q₂ →
      Sat sEnc R.σ (σ2 k) s → R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b ∧ rIn2.BaseFits Kb y)
    (widthI : WidthOK w HB Δ (q₁ + q₂ + 1) ccI.tS)
    (widthP : WidthOK w HB Δ (q₁ + q₂ + 1) ccP.tS)
    (widthC : WidthOK w HB Δ (q₁ + q₂ + 1) ccC.tS)
    (widthR : WidthOK w HB Δ (q₁ + q₂ + 1) ccR.tS)
    (widthO : WidthOK w HB Δ (q₁ + q₂ + 1) ccO.tS)
    (widthF : WidthOK w HB Δ (q₁ + q₂ + 1) ccF.tS)
    (ΔInit : ccI.tD + (35 * R.init.cost + xI) ≤ Δ)
    (ΔPre : ccP.tD + (35 * R.handlePre.cost + xP) + 2 ≤ Δ)
    (ΔCD : ccC.tD + (35 * R.chDone.cost + xC) ≤ Δ)
    (ΔRes : ccR.tD + (35 * R.resume.cost + xR) ≤ Δ)
    (ΔPost : ccO.tD + (35 * R.handlePost.cost + xO) ≤ Δ)
    (ΔFin : ccF.tD + (35 * R.finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc rIn x ∧ InOK w HB (@BitCodec.encode _ (rIn.wordCodec w) x)) :
    PqResid2SzW w M A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF HB xI xP xC xR xO xF Δ
      (reach1S q₁ σ1) (reach2S q₂ σ2) (reachPS σP πA) q₁ q₂ x Wb Kb := by
  refine
    { envInit := envInit
      envPre := fun n t _ s hq hn _ hs => envPre _ s t (by omega) hs hq
      envCD := fun n _ s b hn _ hs => envCD _ s b (by omega) hs
      envRes := fun _ pv s y hy _ hs => envRes pv s y hy hs.1 hs.2
      envPost := fun n t _ s hq hn _ hs => envPost _ s t (by omega) hs hq
      envFin := fun n _ s b y hy hn _ hs => envFin _ s b y hy (by omega) hs
      blobInit := blobInit
      blobPre := fun n t _ s hq hn _ hs => blobPre _ s t (by omega) hs hq
      blobCD := fun n _ s b hn _ hs => blobCD _ s b (by omega) hs
      blobRes := fun _ pv s y hy _ hs => blobRes pv s y hy hs.1 hs.2
      blobPost := fun n t _ s hq hn _ hs => blobPost _ s t (by omega) hs hq
      blobFin := fun n _ s b y hy hn _ hs => blobFin _ s b y hy (by omega) hs
      widthI := widthI
      widthP := widthP
      widthC := widthC
      widthR := widthR
      widthO := widthO
      widthF := widthF
      ΔInit := ΔInit
      ΔPre := ΔPre
      ΔCD := ΔCD
      ΔRes := ΔRes
      ΔPost := ΔPost
      ΔFin := ΔFin
      fitsInit := ?_
      fitsPre := ?_
      fitsCD := ?_
      fitsRes := ?_
      fitsPost := ?_
      fitsFin := ?_
      reach := reachOK2QY_of_rangeSOKB2 hok hx hQ hY
      inX := inX }
  · obtain ⟨U, hU, _⟩ := hok.init
    exact (hU (.cons x .nil) (envSat_cons sEnc hx trivial)).1
  · intro n t _ s hq hn _ hs
    exact (hok.pre _ (show q₁ - (n + 1) < q₁ by omega) (.cons s (.cons (Cd.qenc t) .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hQ t hq) trivial))).1
  · intro n _ s b hn _ hs
    exact (hok.cd _ (show q₁ - n ≤ q₁ by omega) (.cons s (.cons b .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hb b) trivial))).1
  · intro _ pv s y hy _ hs
    exact (hok.res (.cons s (.cons pv (.cons y .nil)))
      (envSat_cons sEnc hs.2 (envSat_cons sEnc hs.1 (envSat_cons sEnc (hY y hy) trivial)))).1
  · intro n t _ s hq hn _ hs
    exact (hok.post _ (show q₂ - (n + 1) < q₂ by omega) (.cons s (.cons (Cd.qenc t) .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hQ t hq) trivial))).1
  · intro n _ s b y hy hn _ hs
    exact (hok.fin _ (show q₂ - n ≤ q₂ by omega) (.cons s (.cons b (.cons y .nil)))
      (envSat_cons sEnc hs (envSat_cons sEnc (hb b) (envSat_cons sEnc (hY y hy) trivial)))).1

end Computational.Proofs.WordRAM.Compile.PqResid2S
