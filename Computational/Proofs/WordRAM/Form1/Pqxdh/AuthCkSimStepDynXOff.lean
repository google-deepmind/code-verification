/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps  -- proof-setup: allow-public-import

/-!
# Kind `≠ 0` cap-free per-step `exactX` bound for `canonAuCkR.handle` (`#17 PQ-AU-SIM-ck`)
(`AuthCkSimStepDynXOff`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

1. `compLoopCaps_canonAuthPrimC`: the `pqAuthPrimIface` canonicalizer leaves loop caps unchanged;
2. `S`-free generic RO arms `ckRoArmG` / `ckRoRootArmG` with `evalCompDXG` certificates closed by
   `rfl` for symbolic AVL cap `K`;
3. dispatch descents `dynX_ckHandle_ro` / `dynX_ckHandle_roRoot`;
4. **`canonAuCk_handle_exactX_off_le`**: on every kind-`≠ 0` query,
   `exactX ≤ 4610 + 450·H + 6·Lq + 129·(H·Lq)` with `H = avlHeightCap K_cap`; no wire caps.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff

open _root_.ReductionDsl (Comp Ty PB pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR tightWidths
  CanonWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roFixedShadowArmC roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckRebuildE
  prfCk1KeyKindProgH prfCkKindHandleC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK EnvBShp FuelPoly
  FuelPoly.eval LoopCapTag compLoopCaps evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_mapQueryComp
  compLoopCaps_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (authQ_bshpOK bshpBot
  dynX_le_of_certPoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkOpH_ok auCkRawCH
  auCkRawCH_ok auCkRawAns auCkRawTightSiteD ckStBShp CkDynStInv canonAuCk_handle_exactX_le_rawDynX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (ckRoArmC ckRoRootArmC
  prfCkKindHandleC_eq dynX_dispatch_8 dynX_dispatch_9)

/-! ## §1. Loop caps are invariant under `canonAuthPrimC` -/

theorem compLoopCaps_canonAuthPrimC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLoopCaps (canonAuthPrimC W c) = compLoopCaps c :=
  compLoopCaps_mapQueryComp _ (fun g e => compLoopCaps_canonAuthPTagQuery W
    (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g e) c

/-! ## §2. `S`-free generic RO arms and their certificates -/

/-- `ckRoArmC` with the `S`-independent codec types and only the AVL cap as parameter. -/
@[expose] def ckRoArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [PB 192, CkStTy, authQT] (.prod authRT CkStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiAuthPrim K
      (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))

/-- `ckRoRootArmC` with the `S`-independent codec types and only the AVL cap as parameter. -/
@[expose] def ckRoRootArmG (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CkStTy, authQT] (.prod authRT CkStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim K
      (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def ckRoEnvShpG : EnvBShp [PB 192, CkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons ckStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

@[expose] def ckRoRootEnvShpG : EnvBShp [.prod (PB 32) (PB 32), CkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons ckStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

/-- Certified fuel polynomial of the ck `roQuery` arm. -/
@[expose] def ckRoArmPoly : FuelPoly := ⟨4610, 0, 0, 0, 0, 0, 86, 3, 63, 0, 0⟩

/-- Certified fuel polynomial of the ck `roRootQuery` arm. -/
@[expose] def ckRoRootArmPoly : FuelPoly := ⟨3452, 0, 0, 0, 0, 0, 450, 6, 129, 0, 0⟩

theorem ckRoArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.hCap, .hCap] ckRoEnvShpG
      (canonAuthPrimC tightWidths (ckRoArmG K))).map (·.1) = some ckRoArmPoly := by
  rfl

theorem ckRoRootArmG_cert (K : ℕ) :
    (evalCompDXG auCkOpH auCkRawCH [.hCap, .hCap] ckRoRootEnvShpG
      (canonAuthPrimC tightWidths (ckRoRootArmG K))).map (·.1) = some ckRoRootArmPoly := by
  rfl

theorem ckRoArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckRoArmG K)) = [avlHeightCap K, avlHeightCap K] := by
  rw [compLoopCaps_canonAuthPrimC]
  rfl

theorem ckRoRootArmG_caps (K : ℕ) :
    compLoopCaps (canonAuthPrimC tightWidths (ckRoRootArmG K)) =
      [avlHeightCap K, avlHeightCap K] := by
  rw [compLoopCaps_canonAuthPrimC]
  rfl

/-! ## §3. Dispatch descents to the RO arms -/

section Descent

variable (A : AnsPred pqAuthPrimIface) (W : SiteD pqAtomicOps pqAuthPrimIface)

theorem dynX_ckHandle_ro (S : Setup) (b : QueryBudget) (s : CkStTy.denote) (t : AuthQuery S)
    (x : (PB 192).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRoArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_8 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_roRoot (S : Setup) (b : QueryBudget) (s : CkStTy.denote) (t : AuthQuery S)
    (x : (Ty.prod (PB 32) (PB 32)).denote)
    (hq : (authCodec S).qenc t =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRoRootArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_9 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

end Descent

/-! ## §4. Kind `≠ 0` per-step bound -/

/-- **Kind `≠ 0` per-step bound, cap-free.** On every RO query, `exactX` of `canonAuCkR.handle`
is at most the coefficient-wise maximum of the two certified RO-arm polynomials. -/
theorem canonAuCk_handle_exactX_off_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) (hs : CkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      4610 + 450 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap + 6 * Lq +
        129 * (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap * Lq) := by
  have hcap : CapsOK (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
      ([avlHeightCap (AuthKindFuels.ofBudget S b).K_cap,
        avlHeightCap (AuthKindFuels.ofBudget S b).K_cap] ++ [])
      [LoopCapTag.hCap, LoopCapTag.hCap] := ⟨le_refl _, le_refl _, trivial⟩
  have hRo := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w)
    (AuthKindFuels.ofBudget S b)
    (AuthKindFuels.ofBudget S b).M_dh Lq (auCkOpH_ok _ _ _ hw) (auCkRawCH_ok _ _ _ (pos64 hw) hw2)
    _ _ _ _ (ckRoArmG_cert (AuthKindFuels.ofBudget S b).K_cap)
    (by rw [ckRoArmG_caps]; exact hcap)
  have hRoot := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w)
    (AuthKindFuels.ofBudget S b)
    (AuthKindFuels.ofBudget S b).M_dh Lq (auCkOpH_ok _ _ _ hw) (auCkRawCH_ok _ _ _ (pos64 hw) hw2)
    _ _ _ _ (ckRoRootArmG_cert (AuthKindFuels.ofBudget S b).K_cap)
    (by rw [ckRoRootArmG_caps]; exact hcap)
  have hQ := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX.BShpOK.mono hq _ _ _
    (authQ_bshpOK S t)
  refine (canonAuCk_handle_exactX_le_rawDynX S b (pos64 hw) _).trans ?_
  cases t with
  | roQuery sec =>
      refine (le_of_eq (dynX_ckHandle_ro _ _ S b s (.roQuery sec) _ rfl)).trans ?_
      refine (hRo (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckRoArmPoly]
      omega
  | roRootQuery rk dh =>
      refine (le_of_eq (dynX_ckHandle_roRoot _ _ S b s (.roRootQuery rk dh) _ rfl)).trans ?_
      refine (hRoot (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      simp only [FuelPoly.eval, ckRoRootArmPoly]
      omega
  | _ => exact (hk rfl).elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff
