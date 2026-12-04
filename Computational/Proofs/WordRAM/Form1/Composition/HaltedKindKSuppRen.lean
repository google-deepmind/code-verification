/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `CSuppNF` in exported transport statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`renComp`, `wk1Comp` in exported transport statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

/-!
# `KSuppNF` renaming transports (`HaltedKindKSuppRen`, #66 Track B)

Untrusted, proofs only. These transport NF support triples across source-level renamings
`renComp f c` and `wk1Comp c`. They use D1's exact commutations `renComp_eq_renameM` and
`lowerKindC_renameM` (`HaltedKindDrSimSOKD`) together with the generic `CSuppNF.renameM_pull`.
They carry no size, fits or cost content.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty Var atomicE2EOps atomicSig
  e2eKeyIndTargetIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp wk1Comp wk1Ren)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd wireEval_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF KSuppNF env_eta_cons
  kSuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindC_renameM
  renComp_eq_renameM)

/-- **Renaming with a pull-back witness** (generic): every target environment satisfying `P'`
pulls back along `ξ` to a source environment satisfying `P`, and the posts transfer. -/
theorem CSuppNF.renameM_pull {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ Δ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop}
    {P' : Env Δ → Prop} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    {R' : Env Δ → t.denote → Prop} (h : CSuppNF A P c R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    CSuppNF A P' (c.renameM ξ) R' := by
  intro ρ' hp y hy
  obtain ⟨ρ, hρ, hξ, hR⟩ := hpull ρ' hp
  rw [wireEval_renameM c ξ ρ ρ' hξ] at hy
  exact hR y (h ρ hρ y hy)

/-- Variable lookup through `wk1Ren` reads the head. -/
theorem get_wk1Ren {S₀ : Sig} {a : Ty S₀} {Γ : List (Ty S₀)} (ρ' : Env (a :: Γ)) :
    ∀ ⦃u⦄ (v : Var [a] u), ρ'.get (wk1Ren v) = (Env.cons (envHd ρ') .nil : Env [a]).get v
  | _, .zero => by rw [env_eta_cons ρ']; rfl

section Kind

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
  {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- **`renComp` transport** (mirrors `KCOK.renComp`). -/
theorem KSuppNF.renComp {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A P c R)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    KSuppNF S ℓ MP w hw A P' (renComp f c) R' := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [renComp_eq_renameM, lowerKindC_renameM]
  exact CSuppNF.renameM_pull (kSuppNF_iff_cSuppNF.1 hc) (fun ⦃_⦄ v => f v) hpull

/-- **`wk1Comp` transport**: a closed-over-`[a]` computation run in a larger context reads only
the head. -/
theorem KSuppNF.wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env [a] → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) [a] b}
    {R : Env [a] → b.denote → Prop} (hc : KSuppNF S ℓ MP w hw A P c R) :
    KSuppNF S ℓ MP w hw A (fun ρ' : Env (a :: Γ) => P (.cons (envHd ρ') .nil)) (wk1Comp c)
      (fun ρ' y => R (.cons (envHd ρ') .nil) y) :=
  KSuppNF.renComp wk1Ren hc fun ρ' hp => ⟨_, hp, get_wk1Ren ρ', fun _ h => h⟩

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
