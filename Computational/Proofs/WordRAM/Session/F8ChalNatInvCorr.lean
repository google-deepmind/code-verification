/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr -- proof-setup: allow-public-import simFig8StepCorrC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore -- proof-setup: allow-public-import SuppC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import F8ChalNatBase appears in exported signatures

/-!
# `F8ChalNatBase` preservation for the `#51` (`simFig8`) corrupt arm (#22, #51)

Untrusted, proofs only. Every `SuppC` output of `simFig8StepCorrC` (for **any** operator table)
preserves the challenger-nat invariant `F8ChalNatInv.F8ChalNatBase` on its base state:
* `mir.epoch` / `mir.trans` are copied through `mAfterCorrFastE` (a tabled-op-free expression),
* `ssHonest` is copied verbatim,
* `ssChains` is either copied or rewritten by `revealSpkChainsE`, which only touches the `key`
  component of each chain and so keeps every chain epoch.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvCorr

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Env Expr GhostStT Ty atomicSessionOps atomicSig fig8StT smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrChainsUpdE corrSomeOutE
  simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatBase)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
/-- `corrChainsUpdE` keeps every chain epoch `< 2 ^ 60`. -/
private theorem suppE_corrChainsUpdE_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ}
    {cs : (Ty.prod (.list (Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost.ghostChainT
      ℓ Pt)) (.list (Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost.ghostChainT
      ℓ Pt))).denote}
    (hv : SuppE tbl (corrChainsUpdE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE qE stE) ρ cs) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sE ρ s₀ ∧
      ((∀ g ∈ s₀.1.2.2.2.2.2.1.1, g.2.1 < 2 ^ 60) → (∀ g ∈ s₀.1.2.2.2.2.2.1.2, g.2.1 < 2 ^ 60) →
        (∀ g ∈ cs.1, g.2.1 < 2 ^ 60) ∧ (∀ g ∈ cs.2, g.2.1 < 2 ^ 60)) := by
  obtain ⟨_, ⟨s₀, _, hs₀, _, rfl⟩, vc, _, hite⟩ := hv
  refine ⟨s₀, hs₀, fun hA hB => ?_⟩
  cases vc
  · dsimp only at hite
    have h := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hite
    subst h
    exact ⟨hA, hB⟩
  · dsimp only at hite
    obtain ⟨ve, _, hcs⟩ := hite
    cases ve with
    | inl _ =>
        have h := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hcs
        subst h
        exact ⟨hA, hB⟩
    | inr _ =>
        obtain ⟨c1, c2, h1, h2, rfl⟩ := hcs
        have h2' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) h2
        subst h2'
        refine ⟨?_, hB⟩
        obtain ⟨_, ⟨vcs, _, hcs, _, rfl⟩, hmap⟩ := h1
        have hcs' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hcs
        subst hcs'
        have hmap' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hmap
        subst hmap'
        intro g hg
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        have hx' := hA x (List.mem_of_mem_take hx)
        rcases x with ⟨k, rest⟩
        cases k <;> exact hx'

omit [SampleableType Pt] in
/-- `corrSomeOutE` preserves `F8ChalNatBase` from its input state to its output base state. -/
private theorem suppE_corrSomeOutE_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (q qep : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote}
    (hv : SuppE tbl (corrSomeOutE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q sE qE stE) ρ out) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sE ρ s₀ ∧
      (F8ChalNatBase qep s₀.1 → F8ChalNatBase qep out.2.1) := by
  obtain ⟨_, ⟨s₀, _, hs₀, _, rfl⟩, vch, hch, _, _, hret⟩ := hv
  refine ⟨s₀, hs₀, fun hI => ?_⟩
  obtain ⟨⟨hEA, hEB⟩, hTr, hCA, hCB, hHon⟩ := hI
  obtain ⟨s₁, hs₁, hchI⟩ := suppE_corrChainsUpdE_nat tbl _ _ _ hch
  obtain ⟨_, rfl, rfl⟩ := hs₁
  obtain ⟨hchA, hchB⟩ := hchI hCA hCB
  obtain ⟨_, sC', _, hsC', rfl⟩ := hret
  obtain ⟨vb, _, hb, _, rfl⟩ := hsC'
  obtain ⟨vm, _, hm, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vhon, _, hhon, ⟨vc, _, hc, _, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  have hm' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hm
  have hhon' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hhon
  have hc' : vc = vch := hc
  subst hm' hhon' hc'
  exact ⟨⟨hEA, hEB⟩, hTr, hchA, hchB, hHon⟩

private theorem suppC_simFig8StepCorrBody_nat (tbl : OpQTbl AOps T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (idA idB : IdentityKey) (q qep : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    {ρ : Env Γ} {out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote}
    (hv : SuppC tbl (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sE qE) ρ out) :
    ∃ s₀ : (simFullT ℓ Pt).denote, SuppE tbl sE ρ s₀ ∧
      (F8ChalNatBase qep s₀.1 → F8ChalNatBase qep out.2.1) := by
  obtain ⟨_, ⟨s₀, vq, hs₀, _, rfl⟩, vb, _, hbr⟩ := hv
  cases vb
  · dsimp only at hbr
    obtain ⟨vst?, _, ve, hve, hopt⟩ := hbr
    cases hve
    cases vst? with
    | none =>
        obtain ⟨_, sC', _, ⟨p, hp, rfl⟩, rfl⟩ := hopt
        cases hp
        exact ⟨s₀, hs₀, id⟩
    | some _ =>
        obtain ⟨s', ⟨p, hp, rfl⟩, himp⟩ := suppE_corrSomeOutE_nat tbl idA idB q qep _ _ _ hopt
        cases hp
        exact ⟨s₀, hs₀, himp⟩
  · dsimp only at hbr
    obtain ⟨_, sC', _, ⟨p, hp, rfl⟩, rfl⟩ := hbr
    cases hp
    exact ⟨s₀, hs₀, id⟩

/-- **Corrupt arm preserves `F8ChalNatBase`.** For every operator table `tbl`, every `SuppC` output
`v` of `simFig8StepCorrC` started from `[x, qv]` with `F8ChalNatBase qep x.1` satisfies
`F8ChalNatBase qep v.2.1`. -/
theorem f8ChalNatBase_corr (tbl : OpQTbl AOps T') (idA idB : IdentityKey) (q qep : ℕ)
    (x : (simFullT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hI : F8ChalNatBase qep x.1) :
    ∀ v, SuppC tbl (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (.cons x (.cons qv .nil)) v →
      F8ChalNatBase qep v.2.1 := by
  intro v hv
  obtain ⟨v1, _, h1⟩ := hv
  cases v1 with
  | inl _ =>
      obtain ⟨_, _, _, h, rfl⟩ := h1
      have hx : _ = x := h
      subst hx
      exact hI
  | inr _ =>
      obtain ⟨v2, _, h2⟩ := h1
      cases v2 with
      | inl _ =>
          obtain ⟨_, _, _, h, rfl⟩ := h2
          have hx : _ = x := h
          subst hx
          exact hI
      | inr _ =>
          obtain ⟨v3, _, h3⟩ := h2
          cases v3 with
          | inl _ =>
              obtain ⟨_, _, _, h, rfl⟩ := h3
              have hx : _ = x := h
              subst hx
              exact hI
          | inr _ =>
              obtain ⟨v4, _, h4⟩ := h3
              cases v4 with
              | inl _ =>
                  obtain ⟨_, _, _, h, rfl⟩ := h4
                  have hx : _ = x := h
                  subst hx
                  exact hI
              | inr _ =>
                  obtain ⟨s₀, hs₀, himp⟩ := suppC_simFig8StepCorrBody_nat tbl idA idB q qep _ _ h4
                  have hget : s₀ = x := hs₀
                  subst hget
                  exact himp hI

end Computational.Proofs.WordRAM.Session.F8ChalNatInvCorr
