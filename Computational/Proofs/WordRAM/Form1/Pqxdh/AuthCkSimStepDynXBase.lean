/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX  -- proof-setup: allow-public-import

/-!
# Kind-`0` base-arm cap-free per-step `exactX` bound for `canonAuCkR.handle`
(`AuthCkSimStepDynXBase`, `#17 PQ-AU-SIM-ck`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The six non-`send`/`recv` kind-`0` arms (`initPrin`, `corruptIK`, `genSPK`, `genOPK`,
`revealDhSecrets`, `registerKey`) depend on `(S, F)` only through the codec types and `F.K_on`.
We instantiate them at a fixed setup and the fuel bundle `ckFK K`, prove `evalCompDXG`
certificates by `rfl` for symbolic `K`, and assemble **`canonAuCk_handle_exactX_base_le`**:
on every base query `exactX ≤ ckBasePoly.eval F F.M_dh Lq`; no wire caps.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase

open _root_.ReductionDsl (Comp Ty PB pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindHandleC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK EnvBShp FuelPoly
  FuelPoly.eval LoopCapTag compLoopCaps evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (authQ_bshpOK bshpBot
  dynX_le_of_certPoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkOpH_ok auCkRawCH
  auCkRawCH_ok auCkRawAns auCkRawTightSiteD ckStBShp CkDynStInv canonAuCk_handle_exactX_le_rawDynX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (ckInitPrinArmC ckCorruptArmC
  ckGenSpkArmC ckGenOpkArmC ckRevealDhArmC ckRegisterArmC prfCkKindHandleC_eq dynX_dispatch_0
  dynX_dispatch_1 dynX_dispatch_2 dynX_dispatch_3 dynX_dispatch_10 dynX_dispatch_11)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)

/-! ## §1. `S`-free generic base arms -/

/-- A fixed setup used only to instantiate the (setup-independent) base-arm bodies. -/
@[expose] def ckS0 : Setup := ⟨0, 0, 0, 0, 0, 0⟩

/-- The fuel bundle whose only relevant field (`K_on`) is `K`. -/
@[expose] def ckFK (K : ℕ) : AuthKindFuels := ⟨0, 0, 0, 0, K, 0, 0, 0⟩

@[expose] def ckInitPrinArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, authQT] (.prod authRT CkStTy) :=
  ckInitPrinArmC ckS0 (ckFK K)

@[expose] def ckCorruptArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, authQT] (.prod authRT CkStTy) :=
  ckCorruptArmC ckS0 (ckFK K)

@[expose] def ckGenSpkArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, CkStTy, authQT] (.prod authRT CkStTy) :=
  ckGenSpkArmC ckS0 (ckFK K)

@[expose] def ckGenOpkArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), CkStTy, authQT]
      (.prod authRT CkStTy) :=
  ckGenOpkArmC ckS0 (ckFK K)

@[expose] def ckRevealDhArmG :
    Comp pqAtomicOps pqAuthPrimIface [.unit, CkStTy, authQT] (.prod authRT CkStTy) :=
  ckRevealDhArmC ckS0

@[expose] def ckRegisterArmG :
    Comp pqAtomicOps pqAuthPrimIface [PB 32, CkStTy, authQT] (.prod authRT CkStTy) :=
  ckRegisterArmC ckS0

/-- Generic arm environment shape (payload, state, query). -/
@[expose] def ckArmEnvShpG (a : Ty pqAtomicSig) : EnvBShp [a, CkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons ckStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

/-! ## §2. Certificates -/

@[expose] def ckInitPrinPoly : FuelPoly := { FuelPoly.zero with c := 8943585 }
@[expose] def ckCorruptPoly : FuelPoly := FuelPoly.zero
@[expose] def ckGenSpkPoly : FuelPoly := { FuelPoly.zero with c := 78515598 }
@[expose] def ckGenOpkPoly : FuelPoly := { FuelPoly.zero with c := 8943585 }
@[expose] def ckRevealDhPoly : FuelPoly := FuelPoly.zero
@[expose] def ckRegisterPoly : FuelPoly := { FuelPoly.zero with c := 24278358, kL := 441 }

/-- Coefficient-wise maximum of the six base-arm polynomials. -/
@[expose] def ckBasePoly : FuelPoly := { FuelPoly.zero with c := 78515598, kL := 441 }

theorem ckInitPrinArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths (ckInitPrinArmG K))).map (·.1) = some ckInitPrinPoly := by
  rfl

theorem ckCorruptArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn, .kOn] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths (ckCorruptArmG K))).map (·.1) = some ckCorruptPoly := by
  rfl

theorem ckGenSpkArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn, .kOn] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths (ckGenSpkArmG K))).map (·.1) = some ckGenSpkPoly := by
  -- `sigSign 33 → 1569` widening: `CanonComp.pnatSub` is unexposed, so rewrite to `widenPBEX`.
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX.canonAuthPrimC_eq_X]
  rfl

theorem ckGenOpkArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths (ckGenOpkArmG K))).map (·.1) = some ckGenOpkPoly := by
  rfl

theorem ckRevealDhArmG_cert :
    (evalCompDXG auCkOpH auCkRawCH [] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths ckRevealDhArmG)).map (·.1) = some ckRevealDhPoly := by
  rfl

theorem ckRegisterArmG_cert :
    (evalCompDXG auCkOpH auCkRawCH [] (ckArmEnvShpG _)
      (canonAuthPrimC tightWidths ckRegisterArmG)).map (·.1) = some ckRegisterPoly := by
  rfl

theorem ckInitPrinArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckInitPrinArmG K)) = [K] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

theorem ckCorruptArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckCorruptArmG K)) = [K, K] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

theorem ckGenSpkArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckGenSpkArmG K)) = [K, K] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

theorem ckGenOpkArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckGenOpkArmG K)) = [K] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

theorem ckRevealDhArmG_caps :
    compLoopCaps (canonAuthPrimC tightWidths ckRevealDhArmG) = [] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

theorem ckRegisterArmG_caps :
    compLoopCaps (canonAuthPrimC tightWidths ckRegisterArmG) = [] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

/-! ## §3. Dispatch descents to the base arms -/

section Descent

variable (A : AnsPred pqAuthPrimIface) (W : SiteD pqAtomicOps pqAuthPrimIface)
  (S : Setup) (b : QueryBudget) (s : CkStTy.denote)

theorem dynX_ckHandle_initPrin (x : ℕ) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inl x) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckInitPrinArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons (Sum.inl x) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_0 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_corrupt (x : ℕ) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inr (Sum.inl x)) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckCorruptArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inl x)) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_1 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_genSpk (x : (Ty.prod .nat .nat : Ty pqAtomicSig).denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckGenSpkArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_2 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_genOpk (x : (Ty.prod .nat (.prod .nat .nat) : Ty pqAtomicSig).denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckGenOpkArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_3 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_revealDh (x : Unit) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRevealDhArmC S))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_10 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_register (x : (PB 32).denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))))))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRegisterArmC S))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_11 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

end Descent

/-! ## §4. Base-arm per-step bound -/

/-- The six base (kind-`0`, non-`send`/`recv`) queries. -/
@[expose] def IsBaseAuthQ {S : Setup} : AuthQuery S → Prop
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .revealDhSecrets
  | .registerKey _ => True
  | _ => False

/-- **Base-arm per-step bound, cap-free.** -/
theorem canonAuCk_handle_exactX_base_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S) (ht : IsBaseAuthQ t)
    (hs : CkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      ckBasePoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq := by
  have hcK : ∀ n, CapsOK (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
      ((List.replicate n (AuthKindFuels.ofBudget S b).K_on) ++ [])
      (List.replicate n LoopCapTag.kOn) := by
    intro n; induction n with
    | zero => trivial
    | succ n ih => exact ⟨le_refl _, ih⟩
  have hQ := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX.BShpOK.mono hq _ _ _
    (authQ_bshpOK S t)
  have hOK := auCkOpH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq hw
  have hCH := auCkRawCH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq
    (pos64 hw) hw2
  refine (canonAuCk_handle_exactX_le_rawDynX S b (pos64 hw) _).trans ?_
  cases t with
  | initPrin u =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ (ckInitPrinArmG_cert (AuthKindFuels.ofBudget S b).K_on)
        (by rw [ckInitPrinArmG_caps]; exact hcK 1)
      refine (le_of_eq (dynX_ckHandle_initPrin _ _ S b s u.val)).trans ?_
      refine (h (.cons u.val (.cons s (.cons ((authCodec S).qenc (.initPrin u)) .nil)))
        ⟨hQ.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckInitPrinPoly, ckBasePoly, FuelPoly.zero]
      omega
  | corruptIK u =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ (ckCorruptArmG_cert (AuthKindFuels.ofBudget S b).K_on)
        (by rw [ckCorruptArmG_caps]; exact hcK 2)
      refine (le_of_eq (dynX_ckHandle_corrupt _ _ S b s u.val)).trans ?_
      refine (h (.cons u.val (.cons s (.cons ((authCodec S).qenc (.corruptIK u)) .nil)))
        ⟨hQ.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckCorruptPoly, ckBasePoly, FuelPoly.zero]
      omega
  | genSPK u j =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ (ckGenSpkArmG_cert (AuthKindFuels.ofBudget S b).K_on)
        (by rw [ckGenSpkArmG_caps]; exact hcK 2)
      refine (le_of_eq (dynX_ckHandle_genSpk _ _ S b s (u.val, j.val))).trans ?_
      refine (h (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil)))
        ⟨hQ.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckGenSpkPoly, ckBasePoly, FuelPoly.zero]
      omega
  | genOPK u j o =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ (ckGenOpkArmG_cert (AuthKindFuels.ofBudget S b).K_on)
        (by rw [ckGenOpkArmG_caps]; exact hcK 1)
      refine (le_of_eq (dynX_ckHandle_genOpk _ _ S b s (u.val, (j.val, o.val)))).trans ?_
      refine (h (.cons (u.val, (j.val, o.val))
          (.cons s (.cons ((authCodec S).qenc (.genOPK u j o)) .nil)))
        ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckGenOpkPoly, ckBasePoly, FuelPoly.zero]
      omega
  | revealDhSecrets =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ ckRevealDhArmG_cert (by rw [ckRevealDhArmG_caps]; trivial)
      refine (le_of_eq (dynX_ckHandle_revealDh _ _ S b s ())).trans ?_
      refine (h (.cons () (.cons s (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))
        ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckRevealDhPoly, ckBasePoly, FuelPoly.zero]
      omega
  | registerKey sk =>
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        _ _ _ _ ckRegisterArmG_cert (by rw [ckRegisterArmG_caps]; trivial)
      refine (le_of_eq (dynX_ckHandle_register _ _ S b s sk)).trans ?_
      refine (h (.cons sk (.cons s (.cons ((authCodec S).qenc (.registerKey sk)) .nil)))
        ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckRegisterPoly, ckBasePoly, FuelPoly.zero]
      omega
  | _ => exact (show False from ht).elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase
