/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfStepHaltedC, simDeliverForgeInitHaltedC appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerDFOKC

/-!
# `HonestSerLe` preservation for the lifted #52 (`simDeliverForge`) init/step comps

Both proofs go through the structural over-approximation `SuppC` of
`OuterDFSimSuppC.gsupp_liftSessReC_sub_suppC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Ops Sig Ty smQT fig8SmIfaceDF)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC simDeliverForgeInitHaltedC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLe HonestSerLeBase
  HonestSerLeDF honestSerLe_nil honestSerLe_cons)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE SuppC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF

section Helpers

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
  {Γ : List (Ty S₀)}

theorem suppE_pair_fst {a b : Ty S₀} {ea : Expr O Γ a} {eb : Expr O Γ b} {ρ : Env Γ}
    {v : (Ty.prod a b).denote} (h : SuppE tbl (.pair ea eb) ρ v) : SuppE tbl ea ρ v.1 := by
  obtain ⟨va, vb, ha, _, rfl⟩ := h
  exact ha

theorem suppE_pair_snd {a b : Ty S₀} {ea : Expr O Γ a} {eb : Expr O Γ b} {ρ : Env Γ}
    {v : (Ty.prod a b).denote} (h : SuppE tbl (.pair ea eb) ρ v) : SuppE tbl eb ρ v.2 := by
  obtain ⟨va, vb, _, hb, rfl⟩ := h
  exact hb

theorem suppE_nil {a : Ty S₀} {ρ : Env Γ} {v : (Ty.list a).denote}
    (h : SuppE tbl (Expr.nil (O := O) (Γ := Γ) (t := a)) ρ v) : v = [] := by
  simpa [SuppE, qFree, Expr.eval] using h

end Helpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

set_option linter.unusedSectionVars false in
/-- **#52 init.** -/
theorem simDeliverForgeInitHaltedC_honestSerLe (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (ρ : Env [.unit]) : ∀ y ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (simDeliverForgeInitHaltedC (ℓ := ℓ) C K Dh encPt encT decT lam)) ρ),
      HonestSerLeDF y.2 := by
  intro y hy
  have hS := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hy
  obtain ⟨_, -, hS⟩ := hS
  have h1 := suppE_pair_fst (suppE_pair_fst (suppE_pair_snd hS))
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost.initSimCE] at h1
  have h2 := suppE_nil (suppE_pair_fst (suppE_pair_snd (suppE_pair_snd (suppE_pair_snd
    (suppE_pair_snd (suppE_pair_fst h1))))))
  show HonestSerLe _
  rw [h2]
  exact honestSerLe_nil

set_option linter.unusedSectionVars false in
/-- **#52 step.** -/
theorem dfStepHaltedC_honestSerLe (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (hρ : HonestSerLeDF (envHd ρ)) :
    ∀ y ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)) ρ),
      HonestSerLeDF y.2 := by
  intro y hy
  have hS := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hy
  have hG : OuterDFSimHonestSerGInv.GEnv (OuterDFSimHonestSerDFOKC.H22 ℓ Pt) OuterDFSimHonestSerDFOKC.P22 ρ := by
    cases ρ with
    | cons s ρ' =>
      cases ρ' with
      | cons qv ρ'' =>
        cases ρ''
        exact ⟨OuterDFSimHonestSerDFOKC.G_dfHalted_of hρ, OuterDFSimHonestSerDFOKC.G_of_noHB' _ (by rfl), trivial⟩
  have hY := OuterDFSimHonestSerGInv.suppC_G _ _ _ _
    (OuterDFSimHonestSerDFOKC.dfStepHaltedC_okc C K idA idB Dh encPt encT decT lam qep q) hG hS
  exact OuterDFSimHonestSerDFOKC.honestDF_of_G hY.2.2

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF
