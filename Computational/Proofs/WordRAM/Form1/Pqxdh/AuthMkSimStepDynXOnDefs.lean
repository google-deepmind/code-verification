/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenAIRfl  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsSendF
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsSendT
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsRecvF
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsRecvT

/-!
# Kind-`0` `canonAuMkR.handle` arm certificates: shared definitions (`AuthMkSimStepDynXOnDefs`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The symbolic loop caps / tags and the certified fuel polynomials of the ten online arms of
`prfMkKindHandleC`, the base-arm certificates, and the `polyB` certificate form.

A certificate is stated as `polyB (evalCompDXG … (mapQueryComp canonPrfMkQueryX arm)) p = true`
(a conjunction of `Nat.beq`s) and closed by `kernel_rfl`: the kernel then evaluates the
evaluator by `whnf` to numerals. Stating it as `… = some p` instead makes the kernel's lazy-delta
defeq check explore the (large) unevaluated term and exhausts memory on the send/recv arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp FuelPoly LoopCapTag
  compLoopCaps evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX canonPrfMkC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (OnEnv OnOut armInitPrin
  armCorrupt armGenSpk armGenOpk armRegister armRevealDh armSend armRecv onEnvShp ArmLe)

/-! ## §1. The `polyB` certificate form -/

/-- Boolean field-wise equality check of an evaluator result against a fuel polynomial. -/
@[expose] def polyB : Option FuelPoly → FuelPoly → Bool
  | none, _ => false
  | some p, q => p.c.beq q.c && p.kOn.beq q.kOn && p.kOn2.beq q.kOn2 && p.kDh.beq q.kDh &&
      p.kDh2.beq q.kDh2 && p.kRo.beq q.kRo && p.kH.beq q.kH && p.kL.beq q.kL &&
      p.kHL.beq q.kHL && p.kOnL.beq q.kOnL && p.kDhL.beq q.kDhL

theorem polyB_sound : ∀ (o : Option FuelPoly) (q : FuelPoly), polyB o q = true → o = some q
  | none, _, h => by simp [polyB] at h
  | some ⟨_, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, h => by
      simp only [polyB, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
      subst_vars; rfl

/-- A `polyB` certificate on the `mapQueryComp` form gives the `evalCompDXG` certificate on
`canonPrfMkC`. -/
theorem cert_of_polyB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ) (p : FuelPoly)
    (h : polyB ((evalCompDXG auMkOpH auMkRawCH cs sh
      (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e) c)).map (·.1)) p = true) :
    (evalCompDXG auMkOpH auMkRawCH cs sh (canonPrfMkC tightWidths c)).map (·.1) = some p := by
  rw [canonPrfMkC_eq_X]; exact polyB_sound _ _ h

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (auMkRawAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH_ok auMkRawCH_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (dynX_le_of_certPoly)

/-- An arm certificate plus its caps give the arm's `ArmLe` bound. -/
theorem armLe_of_cert (S : Setup) {arg : Ty pqAtomicSig} {w : ℕ} (hw : 64 ≤ w) (hw2 : w ≤ 192)
    (F : AuthKindFuels) (Lq : ℕ) (c : Comp pqAtomicOps pqPrfMkIface (OnEnv S arg) (OnOut S))
    (cs : List LoopCapTag) (p : FuelPoly)
    (hc : (evalCompDXG auMkOpH auMkRawCH cs (onEnvShp S arg) (canonPrfMkC tightWidths c)).map (·.1) =
      some p)
    (hk : CapsOK F F.M_dh (compLoopCaps (canonPrfMkC tightWidths c) ++ []) cs) :
    ArmLe S w Lq (p.eval F F.M_dh Lq) c :=
  dynX_le_of_certPoly (A := auMkRawAns) F F.M_dh Lq (auMkOpH_ok _ _ _ hw)
    (auMkRawCH_ok _ _ _ (by omega) hw2) _ cs _ p hc hk

/-! ## §2. Base arms -/

/-- Certified fuel polynomial of the `initPrin` / `genOPK` arms. -/
@[expose] def initPrinPoly : FuelPoly := ⟨8943634, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Certified fuel polynomial of the `genSPK` arm. -/
@[expose] def genSpkPoly : FuelPoly := ⟨78515794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Certified fuel polynomial of the `register` arm. -/
@[expose] def registerPoly : FuelPoly := ⟨24278456, 0, 0, 0, 0, 0, 0, 441, 0, 0, 0⟩
/-- A bound on all six base-arm polynomials (coefficient-wise maximum). -/
@[expose] def basePoly : FuelPoly := ⟨78515794, 0, 0, 0, 0, 0, 0, 441, 0, 0, 0⟩

section Base

variable (S : Setup) (F : AuthKindFuels)

theorem armInitPrin_cert :
    (evalCompDXG auMkOpH auMkRawCH [.kOn] (onEnvShp S _)
      (canonPrfMkC tightWidths (armInitPrin S F))).map (·.1) = some initPrinPoly :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armCorrupt_cert :
    (evalCompDXG auMkOpH auMkRawCH [.kOn, .kOn] (onEnvShp S _)
      (canonPrfMkC tightWidths (armCorrupt S F))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armGenSpk_cert :
    (evalCompDXG auMkOpH auMkRawCH [.kOn, .kOn] (onEnvShp S _)
      (canonPrfMkC tightWidths (armGenSpk S F))).map (·.1) = some genSpkPoly :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armGenOpk_cert :
    (evalCompDXG auMkOpH auMkRawCH [.kOn] (onEnvShp S _)
      (canonPrfMkC tightWidths (armGenOpk S F))).map (·.1) = some initPrinPoly :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armRegister_cert :
    (evalCompDXG auMkOpH auMkRawCH [] (onEnvShp S _)
      (canonPrfMkC tightWidths (armRegister S))).map (·.1) = some registerPoly :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armRevealDh_cert :
    (evalCompDXG auMkOpH auMkRawCH [] (onEnvShp S _)
      (canonPrfMkC tightWidths (armRevealDh S))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

theorem armInitPrin_caps : compLoopCaps (canonPrfMkC tightWidths (armInitPrin S F)) = [F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

theorem armCorrupt_caps :
    compLoopCaps (canonPrfMkC tightWidths (armCorrupt S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

theorem armGenSpk_caps :
    compLoopCaps (canonPrfMkC tightWidths (armGenSpk S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

theorem armGenOpk_caps : compLoopCaps (canonPrfMkC tightWidths (armGenOpk S F)) = [F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

theorem armRegister_caps : compLoopCaps (canonPrfMkC tightWidths (armRegister S)) = [] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

theorem armRevealDh_caps : compLoopCaps (canonPrfMkC tightWidths (armRevealDh S)) = [] := by
  rw [compLoopCaps_canonPrfMkC]; kernel_rfl

end Base

/-- The six base arms are each bounded by `basePoly`. -/
theorem base_armLe (S : Setup) {w : ℕ} (hw : 64 ≤ w) (hw2 : w ≤ 192) (F : AuthKindFuels)
    (Lq : ℕ) :
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armInitPrin S F) ∧
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armCorrupt S F) ∧
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armGenSpk S F) ∧
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armGenOpk S F) ∧
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armRevealDh S) ∧
    ArmLe S w Lq (basePoly.eval F F.M_dh Lq) (armRegister S) := by
  have mono : ∀ {arg : Ty pqAtomicSig} {c : Comp pqAtomicOps pqPrfMkIface (OnEnv S arg) (OnOut S)}
      {p : FuelPoly}, ArmLe S w Lq (p.eval F F.M_dh Lq) c → p.c ≤ 78515794 → p.kOn = 0 →
      p.kOn2 = 0 → p.kDh = 0 → p.kDh2 = 0 → p.kRo = 0 → p.kH = 0 → p.kL ≤ 441 → p.kHL = 0 →
      p.kOnL = 0 → p.kDhL = 0 → ArmLe S w Lq (basePoly.eval F F.M_dh Lq) c := by
    intro arg c p h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ρ hρ
    refine (h ρ hρ).trans ?_
    simp only [FuelPoly.eval, basePoly, h2, h3, h4, h5, h6, h7, h9, h10, h11]
    gcongr
  have hK : ∀ (l : List ℕ) (ts : List LoopCapTag), l = [F.K_on] ∨ l = [F.K_on, F.K_on] →
      ts = List.replicate l.length .kOn → CapsOK F F.M_dh (l ++ []) ts := by
    rintro l ts (rfl | rfl) rfl <;>
      simp [CapsOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.LoopCapTag.ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armInitPrin_cert S F)
      (by rw [armInitPrin_caps]; exact hK _ _ (.inl rfl) rfl))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armCorrupt_cert S F)
      (by rw [armCorrupt_caps]; exact hK _ _ (.inr rfl) rfl))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armGenSpk_cert S F)
      (by rw [armGenSpk_caps]; exact hK _ _ (.inr rfl) rfl))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armGenOpk_cert S F)
      (by rw [armGenOpk_caps]; exact hK _ _ (.inl rfl) rfl))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armRevealDh_cert S)
      (by rw [armRevealDh_caps]; trivial))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
  · exact mono (armLe_of_cert S hw hw2 F Lq _ _ _ (armRegister_cert S)
      (by rw [armRegister_caps]; trivial))
      (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl

/-! ## §3. Send / recv arms: loop caps, tags and polynomials -/

/-- Symbolic loop caps of the `send` arm (both `opk` values). -/
@[expose] def sendCaps (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    F.K_ro, F.K_ro, min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap,
    avlHeightCap F.K_cap]

@[expose] def sendTags : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .const 1, .hCap,
    .hCap, .const 1, .hCap, .hCap]

/-- Symbolic loop caps of the `recvOPK` arm. -/
@[expose] def recvCapsT (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1,
    avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def recvTagsT : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

/-- Symbolic loop caps of the `recvNoOPK` arm. -/
@[expose] def recvCapsF (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
    min F.K_on S.N_dh, min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1,
    avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def recvTagsF : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
    .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

@[expose] def recvCaps (S : Setup) (F : AuthKindFuels) : Bool → List ℕ
  | true => recvCapsT S F
  | false => recvCapsF S F

@[expose] def recvTags : Bool → List LoopCapTag
  | true => recvTagsT
  | false => recvTagsF

theorem armSend_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonPrfMkC tightWidths (armSend S F opk)) = sendCaps S F := by
  -- Per-node walker certificates (`AuthMkSimCapsSend{F,T}`, `#capscut`); the final step
  -- identifies the computed literal list with `sendCaps` by `rfl`.
  rw [compLoopCaps_canonPrfMkC]; cases opk
  · exact (AuthMkSimCapsSendF.caps.cert S F).trans rfl
  · exact (AuthMkSimCapsSendT.caps.cert S F).trans rfl

theorem armRecv_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonPrfMkC tightWidths (armRecv S F opk)) = recvCaps S F opk := by
  -- Per-node walker certificates (`AuthMkSimCapsRecv{F,T}`, assembled from the cut modules
  -- `AuthMkSimCapsRecv{F,T}{A,B,C}`); the final step is `rfl` against `recvCapsF`/`recvCapsT`.
  rw [compLoopCaps_canonPrfMkC]; cases opk
  · exact (AuthMkSimCapsRecvF.caps.cert S F).trans rfl
  · exact (AuthMkSimCapsRecvT.caps.cert S F).trans rfl

theorem sendCaps_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (sendCaps S F ++ []) sendTags := by
  simp only [sendCaps, sendTags, List.append_nil, CapsOK,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

theorem recvCaps_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) (opk : Bool) :
    CapsOK F M (recvCaps S F opk ++ []) (recvTags opk) := by
  cases opk <;>
  simp only [recvCaps, recvTags, recvCapsT, recvTagsT, recvCapsF, recvTagsF, List.append_nil,
    CapsOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

/-- Certified fuel polynomial of the `send` arm (both `opk` values). -/
@[expose] def sendPoly : FuelPoly :=
  ⟨4817056288, 297382014, 0, 0, 0, 222122, 38234911, 18190, 192, 0, 0⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs
