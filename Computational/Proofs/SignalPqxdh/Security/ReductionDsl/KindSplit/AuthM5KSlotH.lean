/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import

/-!
# Hoisted Audit M5 Kind-Split `ReductionDsl` Programs for `ckRecv` and `mkRecv` (`AuthM5KSlotH`)

Hoists `pow8` queries out of `prepareAuthM5Send*` / `finishUnifSend*` / `prepareAuthM5Recv*`
into the `shA` (`idealShadowTy`) state component via `AuthM5KBaseH` and `AuthShadowWrapH`:
- `prfCkRecv1KeyKindProgH` (`pqAuthPrimIface`, hoisting `prfCkRecv1KeyKindProg`),
- `prfMkRecv1KeyKindProgH` (`pqPrfMkIface`, hoisting `prfMkRecv1KeyKindProg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH

open _root_.SignalPqxdh (Setup QueryBudget authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV isSomeE liftPrimComp
  sendQTy recvQTy idealShadowTy pkbOpkB? aNone)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authSendQAtomicTy authRecvQAtomicTy aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy isTargetB2RootKeyE liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  pmsIsIdeal pmsDrKey pmrTag finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishUnifSendHC prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  smForged smTargetKey? smNonB2 smMkSeed smUpd
  slotHaltedAtomE evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  prfCkRecvKindInitC prfCkRecvKindFinishC prfMkRecvKindInitC prfMkRecvKindFinishC)

/-- Hoisted atomic state type for `ckRecv` and `mkRecv`: `m5SlotShadowStTy × shA`. -/
@[reducible, expose] def m5SlotShadowStHTy : Ty pqAtomicSig :=
  .prod m5SlotShadowStTy shA

/-- Hoisted shared clamped `pqxdhOps` send arm for `prfCkRecvH` and `prfMkRecvH`. -/
@[expose] def m5SlotSendHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod m5SlotResLegTy idealShadowTy) :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair (.pair aNone (v mst)) (v metaV)) (v sh))) <|
  bindV (prepareAuthM5SendHC false S K_on K_ro opk (.bool false) mst x) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair (.pair aNone (v mst)) (v metaV)) (v sh))) fun p =>
  .ite (.and (.not (pmsIsIdeal (v p))) (isTargetB2RootKeyE (smTargetKey? (v metaV)) (.fst (pmsDrKey (v p)))))
    (.ret (.pair (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true))) (v sh))) <|
  letV (smNonB2 (v metaV)) fun nonB2 =>
  bindV (finishUnifSendHC p mst nonB2 sh) fun r =>
  .ret (.pair (.pair (.fst (.fst (v r))) (smUpd (v metaV) (nonB2 := .snd (.fst (v r))))) (.snd (v r)))

/-- Hoisted clamped `pqPrimIface` recv arm for `prfCkRecv1KeyKindProgH`. -/
@[expose] def m5SlotRecvPrimHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ recvQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod m5SlotResLegTy idealShadowTy) :=
  bindV (prepareAuthM5RecvHC false S K_on opk mst x sh) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair (.pair aNone (v mst)) (v metaV)) (v sh))) fun p =>
  bindV (evalSlotRecvSchedPreKC K_on K_ro mst metaV p) fun pre? =>
  caseOptV (v pre?) (.ret (.pair (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true))) (v sh))) fun pre =>
  letV (.fst (v pre)) fun schedRes =>
  letV (.fst (.snd (v pre))) fun meta' =>
  letV (.snd (.snd (v pre))) fun targetDk? =>
  bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
      evalSlotTargetForgedPrimKC (smMkSeed (v meta')) (v dk) (v p)) fun fS =>
  letV (pmrTag (v p)) fun tag =>
  bindV (finishAuthM5RecvKC false S K_on tag (v schedRes)) fun fin =>
  .ret (.pair (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS)))) (v sh))

/-- Hoisted clamped `pqPrfMkIface` recv arm for `prfMkRecv1KeyKindProgH`. -/
@[expose] def m5SlotRecvChalHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ recvQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ (.prod m5SlotResLegTy idealShadowTy) :=
  bindV (liftPrimComp (C := msgKeyPrfOracle) (prepareAuthM5RecvHC false S K_on opk mst x sh)) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair (.pair aNone (v mst)) (v metaV)) (v sh))) fun p =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (evalSlotRecvSchedPreKC K_on K_ro mst metaV p)) fun pre? =>
  caseOptV (v pre?) (.ret (.pair (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true))) (v sh))) fun pre =>
  letV (.fst (v pre)) fun schedRes =>
  letV (.fst (.snd (v pre))) fun meta' =>
  letV (.snd (.snd (v pre))) fun targetDk? =>
  bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
      evalSlotTargetForgedChalKC (v dk) (v p)) fun fS =>
  letV (pmrTag (v p)) fun tag =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (finishAuthM5RecvKC false S K_on tag (v schedRes))) fun fin =>
  .ret (.pair (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS)))) (v sh))

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotSendHC`. -/
@[expose] def m5SlotSendClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy) :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  m5SlotSendHC S K_on K_ro opk mst metaV x sh

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotRecvPrimHC`. -/
@[expose] def m5SlotRecvPrimClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy) :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotRecvChalHC`. -/
@[expose] def m5SlotRecvChalClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy) :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh

/-! ### Hoisted `prfCkRecv1KeyKindProgH` -/

/-- Hoisted atomic send arm for `prfCkRecv1KeyKindProgH`. -/
@[expose] def ckRecvArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))

/-- Hoisted atomic recv arm for `prfCkRecv1KeyKindProgH`. -/
@[expose] def ckRecvArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))

/-- Hoisted atomic init for `prfCkRecv1KeyKindProgH`. -/
@[expose] def prfCkRecvKindInitCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit m5SlotShadowStHTy) :=
  shadowInitC (prfCkRecvKindInitC S b) .nil

/-- Hoisted atomic handler for `prfCkRecv1KeyKindProgH`. -/
@[expose] def prfCkRecvKindHandleCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  .ite (slotHaltedAtomE (.fst .v0))
    (.ret (.pair aNoneAtomicE .v0))
    (dispatchAuthQ .v1
      (shadowArmC (slotBaseArmPrimC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
      (shadowArmC (slotBaseArmPrimC (fun mst u => m5CorruptB false F.K_on mst u)))
      (shadowArmC (slotBaseArmPrimC (fun mst x => m5GenSpkB false F.K_on mst x)))
      (shadowArmC (slotBaseArmPrimC (fun mst x => m5GenOpkB false F.K_on mst x)))
      (ckRecvArm_sendH S F true)
      (ckRecvArm_sendH S F false)
      (ckRecvArm_recvH S F true)
      (ckRecvArm_recvH S F false)
      (shadowArmC (slotRoArmC aiAuthPrim F.K_cap))
      (shadowArmC (slotRoRootArmC aiAuthPrim F.K_cap))
      (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
      (shadowArmC (slotBaseArmPrimC (fun mst sk => m5RegisterB false mst sk))))

/-- Hoisted atomic finish for `prfCkRecv1KeyKindProgH`. -/
@[expose] def prfCkRecvKindFinishCH :
    Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, .bool] .bool :=
  shadowFstC prfCkRecvKindFinishC

/-- Hoisted kind-split `CostedReduction` for recv-side `PrfChainKey` (`ckRecv`). -/
@[expose] def prfCkRecv1KeyKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool where
  σ      := m5SlotShadowStHTy
  init   := prfCkRecvKindInitCH S b
  handle := prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)
  finish := prfCkRecvKindFinishCH

/-! ### Hoisted `prfMkRecv1KeyKindProgH` -/

/-- Hoisted atomic send arm for `prfMkRecv1KeyKindProgH`. -/
@[expose] def mkRecvArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))

/-- Hoisted atomic recv arm for `prfMkRecv1KeyKindProgH`. -/
@[expose] def mkRecvArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))

/-- Hoisted atomic init for `prfMkRecv1KeyKindProgH`. -/
@[expose] def prfMkRecvKindInitCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit m5SlotShadowStHTy) :=
  shadowInitC (prfMkRecvKindInitC S b) .nil

/-- Hoisted atomic handler for `prfMkRecv1KeyKindProgH`. -/
@[expose] def prfMkRecvKindHandleCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  .ite (slotHaltedAtomE (.fst .v0))
    (.ret (.pair aNoneAtomicE .v0))
    (dispatchAuthQ .v1
      (shadowArmC (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
      (shadowArmC (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u)))
      (shadowArmC (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x)))
      (shadowArmC (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x)))
      (mkRecvArm_sendH S F true)
      (mkRecvArm_sendH S F false)
      (mkRecvArm_recvH S F true)
      (mkRecvArm_recvH S F false)
      (shadowArmC (slotRoArmC aiPrfMk F.K_cap))
      (shadowArmC (slotRoRootArmC aiPrfMk F.K_cap))
      (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
      (shadowArmC (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk))))

/-- Hoisted atomic finish for `prfMkRecv1KeyKindProgH`. -/
@[expose] def prfMkRecvKindFinishCH :
    Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, .bool] .bool :=
  shadowFstC prfMkRecvKindFinishC

/-- Hoisted kind-split `CostedReduction` for recv-side `PrfMsgKeys` (`mkRecv`). -/
@[expose] def prfMkRecv1KeyKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool where
  σ      := m5SlotShadowStHTy
  init   := prfMkRecvKindInitCH S b
  handle := prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)
  finish := prfMkRecvKindFinishCH

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
