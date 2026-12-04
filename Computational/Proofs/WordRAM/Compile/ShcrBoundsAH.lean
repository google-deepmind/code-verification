/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

/-!
# `NatRange` SOK boundary phases of `shcrAuth1KeyKindProgH` (`ShcrBoundsAH`)

Untrusted. `SOK` theorems for `shcrKindInitC` (`initSOKA`), the inner `chDone` leg
(`chDoneLegSOKA`), and the inner `finish` / `shcrExtractC` leg (`finishLegSOKA`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrBoundsAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Sat Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ret)
open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy emptyRoBothAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shcrKindInitC)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp mapSampCast tlAuthPrim)

private theorem mem_support_sampleIndex_le {N x : Nat}
    (hx : x ∈ support (_root_.ReductionDsl.sampleIndex N)) : x ≤ N := by
  unfold _root_.ReductionDsl.sampleIndex at hx
  split_ifs at hx with h0
  · simp only [bind_pure_comp, support_map, Set.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Nat.le_of_lt i.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact Nat.zero_le _

/-- Tight `SOK` of `mapSampCast tlAuthPrim (.index N)` with bound `U ≥ N` (instead of `genIfHooks`'s
`2 ^ (bits N + 1)`). -/
theorem sok_sampleIndex {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} {N U : Nat}
    (hN : N ≤ U) (hU : U < 2 ^ w) :
    SOK w enc A ε (mapSampCast (Γ := Γ) tlAuthPrim (.index N)) (show Shp .nat from U) := by
  intro ρ _
  change compFitsW w enc A (Comp.sample (I := pqAuthPrimIface) (.index N) .unit) ρ ∧
    ∀ y ∈ gsupp pqAuthPrimIface A
      (wireEval (Comp.sample (I := pqAuthPrimIface) (.index N) .unit) ρ),
      Sat enc .nat U y
  refine ⟨⟨trivial, fun x hx => ?_⟩, fun y hy => ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (mem_support_sampleIndex_le hx) hN) hU
  · simp only [wireEval] at hy
    exact Nat.le_trans (mem_support_sampleIndex_le (gsupp_coins_subset A _ hy)) hN

/-- `SOK` of `mapSampCast tlAuthPrim .bool`. -/
theorem sok_sampleBool {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} :
    SOK w enc A ε (mapSampCast (Γ := Γ) tlAuthPrim .bool) (show Shp .bool from ()) := by
  intro ρ _
  exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩

theorem initThenSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (.prod (PB 1568) (PB 3168))) .nil)
      ((.bind (mapComp tlAuthPrim
          ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV .sampleBool fun secb =>
            .ret (.pair .litUnit (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.scMk
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptyAuthStE
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v secb))
              (.someE (.pair (.litNat 0) (.litNat 0)))
              (.fst (.var (.vs .vz))) (.snd (.var (.vs .vz))) (.litNat 0) .listNil .listNil
              (.litNat 0) (.fst (.var (.vs .vz)))))) :
            Comp pqxdhOps pqPrimIface [.prod (B 1568) (B 3168)] (.prod .unit shcrStTy)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))) :
        Comp pqAtomicOps pqAuthPrimIface [.prod (PB 1568) (PB 3168)]
          (.prod .unit (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap Bk Nk (.prod .unit (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  refine sok_bind (Shp.unif cap Bk Nk (embedTy (.prod .unit shcrStTy))) ?_ ?_ ?_
  · dsimp only [ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, mapComp]
    refine sok_bind (Shp.unif cap Bk Nk .bool) sok_sampleBool trivial ?_
    refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; try ck_clearLitLB δ; auth_sexpr h cap Bm Nm)
  · exact caps_of_le w _ _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _)
      (h.hCM _ (by decide))
  · refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; try ck_clearLitLB δ; auth_sexpr h cap Bm Nm)

theorem initElseSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hSendTot : min b.q_total S.N_send_tot ≤ Nk)
    (hH : (pqOpHooks cap).Sound enc) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (.prod (PB 1568) (PB 3168))) .nil)
      ((.bind (mapComp tlAuthPrim
          ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (.sampleIndex S.N_id) fun uIdx =>
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (.sampleIndex S.N_recv) fun jIdx =>
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (.sampleIndex (min b.q_total S.N_send_tot)) fun sIdx =>
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV .sampleBool fun secb =>
            .ret (.pair .litUnit (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.scMk
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptyAuthStE
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v secb))
              (.someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v uIdx)
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v jIdx)))
              (.fst (.var (.vs (.vs (.vs (.vs .vz))))))
              (.snd (.var (.vs (.vs (.vs (.vs .vz))))))
              (.litNat 0) .listNil .listNil
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v sIdx)
              (.fst (.var (.vs (.vs (.vs (.vs .vz))))))))) :
            Comp pqxdhOps pqPrimIface [.prod (B 1568) (B 3168)] (.prod .unit shcrStTy)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))) :
        Comp pqAtomicOps pqAuthPrimIface [.prod (PB 1568) (PB 3168)]
          (.prod .unit (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap Bk Nk (.prod .unit (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  have hNkw : Nk < 2 ^ w := by have := h.hNk; have := h.hn; omega
  have hcNat : Caps w .nat (Shp.unif cap Bk Nk .nat) := by
    show MainSecurity.Fits w Nk; unfold MainSecurity.Fits; exact hNkw
  refine sok_bind (Shp.unif cap Bk Nk (embedTy (.prod .unit shcrStTy))) ?_ ?_ ?_
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.ReductionDsl.Comp.sampleIndex, mapComp]
    refine sok_bind (Shp.unif cap Bk Nk .nat) (sok_sampleIndex h.hNid hNkw) hcNat ?_
    refine sok_bind (Shp.unif cap Bk Nk .nat) (sok_sampleIndex h.hNrecv hNkw) hcNat ?_
    refine sok_bind (Shp.unif cap Bk Nk .nat) (sok_sampleIndex hSendTot hNkw) hcNat ?_
    refine sok_bind (Shp.unif cap Bk Nk .bool) sok_sampleBool trivial ?_
    refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; try ck_clearLitLB δ; auth_sexpr h cap Bm Nm)
  · exact caps_of_le w _ _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _)
      (h.hCM _ (by decide))
  · refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; try ck_clearLitLB δ; auth_sexpr h cap Bm Nm)

/-- `SOK` of `shcrKindInitC`: from input shape `unif cap Bp Np` (`Bp ≤ Bk, Np ≤ Nk`), produces
output shape `unif cap Bk Nk` directly (zero `δ` shift needed). -/
theorem initSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hSendTot : min b.q_total S.N_send_tot ≤ Nk)
    (hH : (pqOpHooks cap).Sound enc) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (.prod (PB 1568) (PB 3168))) .nil)
      (shcrKindInitC S b)
      (Shp.unif cap Bk Nk (.prod .unit (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  unfold shcrKindInitC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC
  split_ifs with h0
  · exact initThenSOKA w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h hH
  · exact initElseSOKA w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h hSendTot hH

/-- `SOK` of the inner `chDone` leg of `shcrKindChDoneC`. -/
theorem chDoneLegSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (S : Setup) (b : QueryBudget)
    (Bk Nk : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (hH : (pqOpHooks cap).Sound enc)
    (bA : Shp .bool) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (embedTy shcrStTy)) (.cons bA .nil))
      (mapComp tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrReductionAuthProg S
          (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on).chDone)
      (Shp.unif cap Bk Nk (PB 1568)) :=
  sok_ret (pqOpHooks cap) hH trivial (le_refl _ _)

sok_split_sel finishLegSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    (bA : Shp .bool) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (embedTy shcrStTy))
        (.cons bA (.cons (Shp.unif cap Bp Np (.prod (PB 32) (PB 1568))) .nil)))
      (mapComp tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrReductionAuthProg S
          (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on).finish)
      (Shp.unif cap (Bk + δ) (Nk + δ) (PB 1568))
  sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using auth_wleafB h cap Bm Nm E ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split

end Computational.Proofs.WordRAM.Compile.ShcrBoundsAH
