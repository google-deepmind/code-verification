/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SOK`, `Shp`, `NatReach` in the statements)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`PqResid1W` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire

/-!
# `PqResid1W` from semantic value-range obligations (`PqResid1S`)

Untrusted. `RangeSOKB` is `RangeSOK` with explicit output bounds: the handler's response
lands in a fixed shape `Ur` and the finisher's output in `Uo`. `PqResid1W.of_rangeSOKB`
assembles every field of `PqResid1W` at `Reach := NatReach sEnc R qFuel σA`:
* `fits*` and `reach*` come from `natRange_holesS`;
* `outFits` and `respFits` come from the output bounds;
* the remaining fields (`env*`, `width`, `Δ*`, `inX`) are taken as hypotheses, with the `env*`
  facts stated on shapes (`Sat … (σA k) s`) rather than on `Reach`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqResid1S

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Ty Env Iface GameCodec CostedReduction pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Phase (InvN WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp envSat_cons)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (NatReach Shp.snd)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK RangeSOK natRange_holesS)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (PqResid1W)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

variable (w : Nat) (A : AnsPred I) in
/-- `RangeSOK` (at `sEnc`) with explicit response bound `Ur` and output bound `Uo`. -/
structure RangeSOKB (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (qFuel : Nat)
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut) (Ur : Shp Cd.R)
    (Uo : Shp out) : Prop where
  init : ∃ U, SOK w sEnc A (.cons xA .nil) R.init U ∧ Shp.Le R.σ (Shp.snd U) (σA 0)
  step : ∀ k, k < qFuel →
    SOK w sEnc A (.cons (σA k) (.cons qA .nil)) R.handle
      (show Shp (.prod Cd.R R.σ) from (Ur, σA (k + 1)))
  fin : ∀ k, k ≤ qFuel → SOK w sEnc A (.cons (σA k) (.cons bA .nil)) R.finish Uo

variable {w : Nat} {A : AnsPred I}

theorem RangeSOKB.toRangeSOK {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {qFuel : Nat} {σA : Nat → Shp R.σ} {xA : Shp rIn} {qA : Shp Cd.Q} {bA : Shp aOut}
    {Ur : Shp Cd.R} {Uo : Shp out} (h : RangeSOKB w A R qFuel σA xA qA bA Ur Uo) :
    RangeSOK w sEnc A R qFuel σA xA qA bA where
  init := h.init
  step k hk := ⟨_, h.step k hk, Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _⟩
  fin k hk := ⟨_, h.fin k hk⟩

/-- **Assembly of `PqResid1W` from `RangeSOKB`.** -/
theorem PqResid1W.of_rangeSOKB {M : RAMMacros} {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps I} {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {cc : CodecCode pqAtomicSig} {HB xI xS xF Δ : Nat} {x : rIn.denote} {qFuel Wb L Kb : Nat}
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut) (Ur : Shp Cd.R)
    (Uo : Shp out) (hok : RangeSOKB w A R qFuel σA xA qA bA Ur Uo)
    (hx : Sat sEnc rIn xA x) (hQ : ∀ t, Q_in t → Sat sEnc Cd.Q qA (Cd.qenc t))
    (hb : ∀ b : aOut.denote, Sat sEnc aOut bA b)
    (hUr : ∀ v, Sat sEnc Cd.R Ur v → FitsL Wb L Cd.R v)
    (hUo : ∀ v, Sat sEnc out Uo v → FitsL Wb L out v)
    (envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil))
    (envStep : ∀ k (s : R.σ.denote) t, k < qFuel → Sat sEnc R.σ (σA k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil)))
    (envFin : ∀ k (s : R.σ.denote) (b : aOut.denote), k ≤ qFuel → Sat sEnc R.σ (σA k) s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b .nil)))
    (width : WidthOK w HB Δ qFuel cc.tS)
    (ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ)
    (ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ)
    (ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc rIn x ∧ InOK w HB (@BitCodec.encode _ (rIn.wordCodec w) x))
    (blobInit : rIn.BaseFits Kb x)
    (blobStep : ∀ k (s : R.σ.denote) t, k < qFuel → Sat sEnc R.σ (σA k) s → Q_in t →
      R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t))
    (blobFin : ∀ k (s : R.σ.denote) (b : aOut.denote), k ≤ qFuel → Sat sEnc R.σ (σA k) s →
      R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b) :
    PqResid1W w M A Q_in E EC R cc HB xI xS xF Δ (NatReach sEnc R qFuel σA) x qFuel Wb L Kb := by
  obtain ⟨fI, fS, fF, rI, rS⟩ := natRange_holesS (w := w) (enc := sEnc) (A := A) R qFuel σA xA
    qA bA hok.toRangeSOK x hx Q_in hQ hb (InvN w sEnc HB Δ qFuel R.σ)
  refine
    { envInit := envInit
      envStep := fun n q _ s hn hq _ hs => envStep _ s q (by omega) hs hq
      envFin := fun n _ s b hn _ hs => envFin _ s b (by omega) hs
      blobInit := blobInit
      blobStep := fun n q _ s hn hq _ hs => blobStep _ s q (by omega) hs hq
      blobFin := fun n _ s b hn _ hs => blobFin _ s b (by omega) hs
      width := width
      ΔInit := ΔInit
      ΔStep := ΔStep
      ΔFin := ΔFin
      outFits := ?_
      respFits := ?_
      fitsInit := fI
      fitsStep := fS
      fitsFin := fF
      reachInit := rI
      reachStep := rS
      inX := inX }
  · intro n s b hn hs v hv
    exact hUo v (((hok.fin _ (show qFuel - n ≤ qFuel by omega)) (.cons s (.cons b .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hb b) trivial))).2 v hv)
  · intro n q s hn hq hs v hv
    exact hUr v.1 (((hok.step _ (show qFuel - (n + 1) < qFuel by omega))
      (.cons s (.cons (Cd.qenc q) .nil))
      (envSat_cons sEnc hs (envSat_cons sEnc (hQ q hq) trivial))).2 v hv).1

end Computational.Proofs.WordRAM.Compile.PqResid1S
