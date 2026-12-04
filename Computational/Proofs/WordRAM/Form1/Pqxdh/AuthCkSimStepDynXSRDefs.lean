/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX -- proof-setup: allow-public-import

/-!
# Loop Caps, Fuel Polynomials, & `S`-Free Arm Definitions (`AuthCkSimStepDynXSRDefs`, `#17`)

Untrusted proof module (`std3` axioms only). Defines the symbolic loop-cap lists, tags, fuel
polynomials (`ckSendPoly`, `ckRecvPolyT`, `ckRecvPolyF`, `ckRecvPolyB`, `ckRecvPoly`), `S`-free
arm copies (`ckSendArmQ`, `ckRecvArmQ`), and loop-cap equality certificates for `AuthCkSimStepDynXSR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy syncFixedShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authCkRecvKB
  authCkSendKB ckRebuildE liftAuthPrim1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp FuelPoly LoopCapTag
  compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (bshpBot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (ckStBShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (ckRecvArmC ckSendArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)

/-- Arm environment shape (payload, state, query) at setup `S`. -/
@[expose] def ckArmEnvShpS (S : Setup) (a : Ty pqAtomicSig) : EnvBShp [a, CkStTy, (authCodec S).Q] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons ckStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

/-! ## §1. Loop caps -/

/-- Symbolic loop caps of the `send` arm (both `opk` values). -/
@[expose] def ckSendCaps (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
   min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_ro, F.K_ro, min F.K_on S.N_dh, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap,
   avlHeightCap F.K_cap]

@[expose] def ckSendTags : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .const 1, .hCap, .hCap,
   .const 1, .hCap, .hCap]

/-- Symbolic loop caps of the `recvOPK` arm. -/
@[expose] def ckRecvCapsT (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def ckRecvTagsT : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

/-- Symbolic loop caps of the `recvNoOPK` arm. -/
@[expose] def ckRecvCapsF (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def ckRecvTagsF : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

@[expose] def ckRecvCaps (S : Setup) (F : AuthKindFuels) : Bool → List ℕ
  | true => ckRecvCapsT S F
  | false => ckRecvCapsF S F

@[expose] def ckRecvTags : Bool → List LoopCapTag
  | true => ckRecvTagsT
  | false => ckRecvTagsF

theorem ckSendCaps_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (ckSendCaps S F ++ []) ckSendTags := by
  simp only [ckSendCaps, ckSendTags, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

theorem ckRecvCaps_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) (opk : Bool) :
    CapsOK F M (ckRecvCaps S F opk ++ []) (ckRecvTags opk) := by
  cases opk <;>
  simp only [ckRecvCaps, ckRecvTags, ckRecvCapsT, ckRecvTagsT, ckRecvCapsF, ckRecvTagsF,
    List.append_nil, CapsOK, LoopCapTag.ok, le_refl, Nat.min_le_left, and_self]

/-! ## §2. Fuel Polynomials & `S`-Free Arm Copies -/

@[expose] def ckSendPoly : FuelPoly :=
  ⟨2975399972, 190052417, 0, 0, 0, 222122, 38234911, 13990, 192, 0, 0⟩

@[expose] def ckRecvPolyT : FuelPoly :=
  ⟨1869643169, 2579067268, 0, 0, 0, 190569, 38234911, 14329, 192, 7947, 0⟩

@[expose] def ckRecvPolyF : FuelPoly :=
  ⟨1853185561, 2107333927, 0, 0, 0, 158877, 38234911, 13888, 192, 7065, 0⟩

@[expose] def ckRecvPolyB : Bool → FuelPoly
  | true => ckRecvPolyT
  | false => ckRecvPolyF

/-- Recv-arm polynomial (`recvOPK` dominates `recvNoOPK` coefficient-wise). -/
@[expose] def ckRecvPoly : FuelPoly := ckRecvPolyT

/-- `ckSendArmC` with `S`-free environment/result types. -/
@[expose] def ckSendArmQ (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CkStTy, authQT] (.prod authRT CkStTy) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- `ckRecvArmC` with `S`-free environment/result types. -/
@[expose] def ckRecvArmQ (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, CkStTy, authQT] (.prod authRT CkStTy) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
       .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r)
         (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- Arm environment shape at the `S`-free types. -/
@[expose] def ckArmEnvShpQ (a : Ty pqAtomicSig) : EnvBShp [a, CkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons ckStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

/-- Loop caps of the `S`-free send arm. -/
theorem ckSendArmQ_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonAuthPrimC tightWidths (ckSendArmQ S F opk)) = ckSendCaps S F := by
  rw [compLoopCaps_canonAuthPrimC]; cases opk <;> as_aux_lemma => kernel_rfl

/-- Loop caps of the `S`-free recv arm. -/
theorem ckRecvArmQ_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonAuthPrimC tightWidths (ckRecvArmQ S F opk)) = ckRecvCaps S F opk := by
  rw [compLoopCaps_canonAuthPrimC]; cases opk <;> as_aux_lemma => kernel_rfl

theorem ckSendArm_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonAuthPrimC tightWidths (ckSendArmC S F opk)) = ckSendCaps S F :=
  ckSendArmQ_caps S F opk

theorem ckRecvArm_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLoopCaps (canonAuthPrimC tightWidths (ckRecvArmC S F opk)) = ckRecvCaps S F opk :=
  ckRecvArmQ_caps S F opk

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs
