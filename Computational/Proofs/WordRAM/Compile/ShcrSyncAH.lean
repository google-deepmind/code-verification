/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

/-!
# `NatRange` SOK glue for hoisted shcr shadow sync and shadow-drop wrappers (`ShcrSyncAH`)

Untrusted. Provides:
* `AuthArmHyp.shift`: shifts `(Bk, Nk, δ)` to `(Bk + d, Nk + d, δ')` when `536870912 ≤ δ'` and
  `d + δ' ≤ δ`, allowing multi-leg arms (`sendArm`, `recvArm`, `sendPreArm`, `resume`) to compose
  their per-leg `SOK` theorems sequentially without recompiling any leg.
* `sok_dropShadow0` / `sok_dropShadow1`: renamings along `AuthCoreKArmsH.dropShadow0` and
  `AuthCoreKArmsH.dropShadow1` (used by `syncShcrShadowRespC`, `shcrKindChDoneC`, and
  `shcrKindFinishC`).
* `syncShcrBodySOKA` and `sok_syncShcrShadowResp`: `SOK` for `syncShcrShadowRespC`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrSyncAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp bits_add_le')
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Shp aExpr le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ret sok_rename)
open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy authRespAtomicTy syncRoBothC baseRoCacheE baseRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (syncShcrShadowRespC dropShadow0 dropShadow1)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy compRename)

/-- Shift `(Bk, Nk, δ)` of `AuthArmHyp` to `(Bk + d, Nk + d, δ')` when `536870912 ≤ δ'` and
`d + δ' ≤ δ`. -/
theorem AuthArmHyp.shift {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat}
    {S : Setup} {b : QueryBudget} {Bp Np Bk Nk δ Bm Nm Kio d δ' : Nat}
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hδ' : 536870912 ≤ δ') (hd : d + δ' ≤ δ) :
    AuthArmHyp w cap B_A S b Bp Np (Bk + d) (Nk + d) δ' Bm Nm Kio where
  hn := h.hn
  hw1 := h.hw1
  hm := h.hm
  hBp := by have := h.hBp; omega
  hNp := by have := h.hNp; omega
  hδ := hδ'
  hBk := by have := h.hBk; omega
  hNk := by have := h.hNk; omega
  hBN := h.hBN
  hBk0 := by have := h.hBk0; omega
  hCM := h.hCM
  hL := h.hL
  hKio := h.hKio
  hBA := by have := h.hBA; omega
  hBkNk := by have := h.hBkNk; omega
  hNid := by have := h.hNid; omega
  hNrecv := by have := h.hNrecv; omega
  hNopk := by have := h.hNopk; omega
  hNnoopk := by have := h.hNnoopk; omega
  hNso := by have := h.hNso; omega
  hNsno := by have := h.hNsno; omega
  hKon := by have := h.hKon; omega
  hKon1 := by have := h.hKon1; omega
  hKro := by have := h.hKro; omega
  hKcap := by have := h.hKcap; omega
  hMon := by have := h.hMon; omega
  hMoff := by have := h.hMoff; omega
  hMdh := by have := h.hMdh; omega
  hMsess := by have := h.hMsess; omega
  hAvlH := by have := h.hAvlH; omega
  hAvl512 := h.hAvl512
  hbAvl := h.hbAvl
  hbNp := by have := h.hbNp; omega
  hbNk := (bits_add_le' Nk d).trans (by have := h.hbNk; omega)

/-- Pull-back of a satisfying environment along `AuthCoreKArmsH.dropShadow0`. -/
theorem pull_dropShadow0 {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {s : Shp a} {ε : AEnv Γ} :
    ∀ ρ' : _root_.ReductionDsl.Env (a :: Γ), EnvSat enc (.cons s ε) ρ' →
      ∃ ρ : _root_.ReductionDsl.Env [a], EnvSat enc (.cons s .nil) ρ ∧
        ∀ {t} (v : _root_.ReductionDsl.Var [a] t), ρ'.get (dropShadow0 v) = ρ.get v
  | .cons x _, h => ⟨.cons x .nil, ⟨h.1, trivial⟩, fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v⟩

/-- `SOK` of `.bind (.ret e) (compRename dropShadow0 C)`. -/
theorem sok_dropShadow0 {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {a r : Ty pqAtomicSig} {ε : AEnv Γ}
    {e : Expr pqAtomicOps Γ a} {C : Comp pqAtomicOps pqAuthPrimIface [a] r} (U₀ : Shp a) {U₁ : Shp r}
    (he : SOK w enc A ε (.ret e : Comp pqAtomicOps pqAuthPrimIface Γ a) U₀) (hcap : Caps w a U₀)
    (hC : SOK w enc A (.cons U₀ .nil) C U₁) :
    SOK w enc A ε (.bind (.ret e) (compRename dropShadow0 C)) U₁ :=
  sok_bind U₀ he hcap (sok_rename (fun {_} v => dropShadow0 v) (pull_dropShadow0 (enc := enc)) hC)

/-- Pull-back of a satisfying environment along `AuthCoreKArmsH.dropShadow1`. -/
theorem pull_dropShadow1 {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {s : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {sPair : Shp (.prod s roBothAvlTy)} {ε : AEnv Γ} :
    ∀ ρ' : _root_.ReductionDsl.Env (s :: .prod s roBothAvlTy :: Γ),
      EnvSat enc (.cons sPair.1 (.cons sPair ε)) ρ' →
      ∃ ρ : _root_.ReductionDsl.Env (s :: Γ), EnvSat enc (.cons sPair.1 ε) ρ ∧
        ∀ {t} (v : _root_.ReductionDsl.Var (s :: Γ) t), ρ'.get (dropShadow1 v) = ρ.get v
  | .cons x (.cons _ rest), h => ⟨.cons x rest, ⟨h.1, h.2.2⟩, fun v => by
      cases v with
      | zero => rfl
      | succ _ => rfl⟩

/-- `SOK` of `.bind (.ret (.fst .v0)) (compRename dropShadow1 C)` (used by `shcrKindChDoneC` and
`shcrKindFinishC`). -/
theorem sok_dropShadow1 {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface}
    (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {s r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {sPair : Shp (.prod s roBothAvlTy)} {ε : AEnv Γ}
    {C : Comp pqAtomicOps pqAuthPrimIface (s :: Γ) r} {U : Shp r}
    (hcap : Caps w s sPair.1)
    (hC : SOK w enc A (.cons sPair.1 ε) C U) :
    SOK w enc A (.cons sPair ε) (.bind (.ret (.fst .v0)) (compRename dropShadow1 C)) U :=
  sok_bind sPair.1 (sok_ret H hH trivial (le_refl _ _)) hcap
    (sok_rename (fun {_} v => dropShadow1 v) (pull_dropShadow1 (enc := enc)) hC)

/-- Closed one-variable body of `syncShcrShadowRespC`. -/
@[expose] def syncShcrBodyC (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy]
      (.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)) :=
  .bind (syncRoBothC cap
      (baseRoCacheE (.fst (.snd (.fst .v0))))
      (baseRootRoCacheE (.fst (.snd (.fst .v0))))
      (.snd .v0))
    (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0)))

theorem syncShcrShadowRespC_eq (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    syncShcrShadowRespC cap scsE roBothE =
      .bind (.ret (.pair scsE roBothE)) (compRename dropShadow0 (syncShcrBodyC cap)) := rfl

sok_split_sel syncShcrBodySOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy)) .nil)
      (syncShcrBodyC (AuthKindFuels.ofBudget S b).K_cap)
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)))
  sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; try natr_unfold_local [syncShcrBodyC])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using auth_wleafB h cap Bm Nm E ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split

/-- `SOK` of `syncShcrShadowRespC` in any environment `ε`. -/
theorem sok_syncShcrShadowResp (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (he : (aExpr w (pqOpHooks cap) ε (.pair scsE roBothE)).2)
    (hle : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le _
      (aExpr w (pqOpHooks cap) ε (.pair scsE roBothE)).1
      (Shp.unif cap Bk Nk (.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy))) :
    SOK w enc A ε (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap scsE roBothE)
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  rw [syncShcrShadowRespC_eq]
  refine sok_dropShadow0 (U₀ := Shp.unif cap Bk Nk _)
    (sok_ret (pqOpHooks cap) hH he hle) ?_
    (syncShcrBodySOKA w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA)
  exact caps_of_le w _ _ _
    (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _)
    (h.hCM _ (by decide))

end Computational.Proofs.WordRAM.Compile.ShcrSyncAH
