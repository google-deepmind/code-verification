/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedStepCert` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
-- proof-setup: allow-public-import (`KindStepShp`, `KindStepSem`, `p6SmStep` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
-- proof-setup: allow-public-import (`kindReach_iff` used in the proof)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

/-!
# Post upgrade of the halted DR step certificate (`HaltedKindH7AsmPost`, #67 H7 assembly)

Untrusted, proofs only. The step glue only has to prove a fuel `KCOK` of the DR step, with post
`True`, at the `HaltedStepCertG` pre. `haltedStepCertG_of_fuel` then raises the post to
`KindReach m`, using the closed P6 support facts `KindStepShp` (shape half) and `KindStepSem`
(semantic half), joined by `kindReach_iff`. `KindOK.post` is a guarded-support statement, so this
is the same `∀ y ∈ gsupp` fact.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open _root_.ReductionDsl (Env Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (haltedStepCtx)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepShp
  KindStepSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (KindOK.post_and)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.conseq)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)

/-- `HaltedStepCert` with its pre strengthened by a state predicate `G` on the `(drv, sessH)` state
(route (a′): `G := GsTransWFAll`, supplied by the strengthened P6 `kindReach`). -/
@[expose] def HaltedStepCertG (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (b : QueryBudget) (nIO qStart qInst qep qTot : ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop) (B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KCOK S ℓ w cap MP hWin qc Q_dom (Γ := haltedStepCtx S ℓ Pt Γ')
      (fun ρ => (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
          (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
        G (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B

/-- **Fuel form of `HaltedStepCertG`**: the same `KCOK` (P6 instance), at post `True`. -/
@[expose] def HaltedStepFuel (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (Γ := haltedStepCtx S ℓ Pt Γ')
      (fun ρ => (m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get (.succ .zero)) ∧
        ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
          (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
        G (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ (mpArgsOfBundle MP).P
          (mpArgsOfBundle MP).sp.C (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT
          (mpArgsOfBundle MP).sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart
        (Finset.sup (Finset.range qStart) qs) qep .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) B

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- Generic two-part post upgrade stated over abstract `cm₁`, `cm` so `haltedStepCertG_of_fuel`
never binds `hy : y ∈ gsupp …` on the concrete lowered DR step (keeping
`linter.constructorNameAsVariable`'s binder-type `whnf` O(1)). -/
theorem kindOK_post_of_supp2 {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T} {w' : ℕ}
    {enc : (b : S0.Base) → S0.den b → List Bool} {A : AnsPred I}
    {Qd : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I} {Γ : List (Ty S0)} {t : Ty S0}
    {P P₁ P₂ : Env Γ → Prop} {cm₁ cm : _root_.ReductionDsl.Comp O I Γ t}
    {Q R₁ R₂ R : Env Γ → t.denote → Prop} {B' : ℕ}
    (hcm : cm₁ = cm)
    (h : KindOK w' enc A Qd W P cm Q B')
    (hS : ∀ ρ, P₁ ρ → ∀ y ∈ gsupp I A (wireEval cm₁ ρ), R₁ ρ y)
    (hM : ∀ ρ, P₂ ρ → ∀ y ∈ gsupp I A (wireEval cm₁ ρ), R₂ ρ y)
    (hP₁ : ∀ ρ, P ρ → P₁ ρ)
    (hP₂ : ∀ ρ, P ρ → P₂ ρ)
    (hR : ∀ ρ y, R₁ ρ y → R₂ ρ y → R ρ y) :
    KindOK w' enc A Qd W P cm R B' := by
  subst hcm
  exact KindOK.conseq
    (KindOK.post_and h R (fun ρ hp _ y hy =>
      hR ρ y (hS ρ (hP₁ ρ hp) y hy) (hM ρ (hP₂ ρ hp) y hy)))
    (fun _ hp => hp) (fun _ _ _ h => h.2) le_rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Post upgrade**: the fuel `KCOK` plus the P6 support facts give `HaltedStepCertG`. The two step
terms differ only by reducible aliases (`stOps`, `atomicSmRT`, `stCtx`), hence `with_reducible rfl`;
default-transparency unification would unfold the step computation. -/
theorem haltedStepCertG_of_fuel {G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop}
    {B : ℕ}
    (hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs)
    (hF : HaltedStepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G B) :
    HaltedStepCertG S ℓ w (2 ^ 17) Pt (mpArgsOfBundle MP) hWin qc Q_dom b
      (sessionIOBound ℓ qep n) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs) G B := by
  intro m Γ'
  have hS := hShp m Γ'
  have hM := hSem m Γ'
  rw [p6SmStep_stepC_eq] at hS hM
  exact kindOK_post_of_supp2 (by with_reducible rfl) (hF m Γ') hS hM
    (fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2⟩)
    (fun _ hp => ⟨hp.1.1, ((kindReach_iff _ _ _ _ _ _ _ _).1 hp.1.2.1).2, hp.1.2.2⟩)
    (fun _ _ hr1 hr2 => (kindReach_iff _ _ _ _ _ _ _ _).2 ⟨hr1, hr2⟩)

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost
