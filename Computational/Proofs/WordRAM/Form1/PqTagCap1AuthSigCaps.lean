/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SigArmHyp`, `SOK`, `sig1KeyKindInitC`, `sig1KeyKindFinishC` in statements)
public import Computational.Proofs.WordRAM.Compile.SigAssemblyH
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Boundary `SOK`s (`sigInitSOK`, `sigFinSOK`) and step shift (`sigδ`) for `sigH` (`PqTagCap1AuthSigCaps`)

Untrusted, proof-side only. Provides the `SOK` boundary theorems `sigInitSOK` and `sigFinSOK` and
step shift `sigδ` for `sigKeyInd1KeyKindAtomicProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Ty Comp pqAtomicSig PB pqSigAndDdhIface)
open _root_.SignalPqxdh (Setup QueryBudget activeIdCount)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp mapSampCast tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyActiveKindStTy
  sig1KeyKindBaseInit sig1KeyKindBaseFinish sig1KeyKindInitC sig1KeyKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Sat Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ret sok_runAt2)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-- Step shift `67108864 = 2 ^ 26` (`= 65536 * 1024`), satisfying `65536 * E ≤ sigδ` at `E = 1024`. -/
@[expose] def sigδ : Nat := 67108864

open OracleComp in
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

private theorem sok_sampleIndex_sigDdh {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred pqSigAndDdhIface}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} {N U : Nat}
    (hN : N ≤ U) (hU : U < 2 ^ w) :
    SOK w enc A ε (mapSampCast (Γ := Γ) tlSigDdhKeyInd (.index N)) (show Shp .nat from U) := by
  intro ρ _
  change compFitsW w enc A (Comp.sample (I := pqSigAndDdhIface) (.index N) .unit) ρ ∧
    ∀ y ∈ gsupp pqSigAndDdhIface A
      (wireEval (Comp.sample (I := pqSigAndDdhIface) (.index N) .unit) ρ),
      Sat enc .nat U y
  refine ⟨⟨trivial, fun x hx => ?_⟩, fun y hy => ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (mem_support_sampleIndex_le hx) hN) hU
  · simp only [wireEval] at hy
    exact Nat.le_trans (mem_support_sampleIndex_le (gsupp_coins_subset A _ hy)) hN

private theorem sok_sampleBool_sigDdh {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred pqSigAndDdhIface}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} :
    SOK w enc A ε (mapSampCast (Γ := Γ) tlSigDdhKeyInd .bool) (show Shp .bool from ()) := by
  intro ρ _
  exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩

theorem sigInitSOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hSent : keyIndSentinel S b ≤ Nk)
    (hBud : activeSigBudget S b ≤ Nk)
    (hH : (pqOpHooks cap).Sound sEnc) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bp Np (PB 32)) .nil)
      (sig1KeyKindInitC S b)
      (Shp.unif cap Bk Nk (.prod .unit sig1KeyActiveKindStTy)) := by
  have hNkw : Nk < 2 ^ w := by have := h.hNk; have := h.hn; omega
  have hcNat : Caps w .nat (Shp.unif cap Bk Nk .nat) := by
    show Fits w Nk; unfold Fits; exact hNkw
  have hActId : activeIdCount S b.q_on ≤ Nk :=
    (Nat.min_le_right b.q_on S.N_id).trans h.hNid
  unfold sig1KeyKindInitC sig1KeyKindBaseInit
  refine sok_bind (Shp.unif cap Bk Nk (embedTy (.prod .unit sig1KeyActiveStTy))) ?_ ?_ ?_
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBool, mapComp]
    refine sok_bind (Shp.unif cap Bk Nk .nat) (sok_sampleIndex_sigDdh hActId hNkw) hcNat ?_
    refine sok_bind (Shp.unif cap Bk Nk .bool) sok_sampleBool_sigDdh trivial ?_
    split_ifs with h0
    · refine sok_ret (pqOpHooks cap) hH ?_ ?_
      all_goals (have h' := h; cases h'; sig_sexpr h cap Bm Nm)
    · refine sok_ret (pqOpHooks cap) hH ?_ ?_
      all_goals (have h' := h; cases h'; sig_sexpr h cap Bm Nm)
  · exact caps_of_le w _ _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _)
      (h.hCM _ (by decide))
  · refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; sig_sexpr h cap Bm Nm)

theorem sigFinSOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound sEnc) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bk Nk sig1KeyActiveKindStTy) (.cons (show Shp .bool from ()) .nil))
      sig1KeyKindFinishC
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (PB 1569) (PB 64))) := by
  unfold sig1KeyKindFinishC sig1KeyKindBaseFinish
  refine sok_runAt2 (pqOpHooks cap) hH
    (Shp.unif cap Bk Nk (embedTy sig1KeyActiveStTy))
    (show Shp .bool from ())
    trivial (le_refl _ _) ?_ trivial (le_refl _ _) trivial ?_
  · exact caps_of_le w _ _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _)
      (h.hCM _ (by decide))
  · dsimp only [mapComp]
    refine sok_ret (pqOpHooks cap) hH ?_ ?_
    all_goals (have h' := h; cases h'; sig_sexpr h cap Bm Nm)

end Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps
