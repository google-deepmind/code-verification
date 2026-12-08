/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import

/-!
# Hoisted Audit M5 Kind-Split `ReductionDsl` Programs for `ckSend` and `mkSend` (`AuthM5KSendH`)

Hoists `pow8` queries out of `prepareAuthM5Send*` / `prepareAuthM5Recv*` into the `shA`
(`idealShadowTy`) state component via `AuthM5KBaseH` and `AuthShadowWrapH`:
- `prfCkSend1KeyKindProgH` (`pqAuthPrimIface`, hoisting `prfCkSend1KeyKindProg`),
- `prfMkSend1KeyKindProgH` (`pqPrfMkIface`, hoisting `prfMkSend1KeyKindProg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH

open _root_.SignalPqxdh (Setup QueryBudget authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy tlAuthPrim tlPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV
  isSomeE firstMsgADE queryPrim liftPrimComp
  authRespTy sendQTy recvQTy idealShadowTy
  peIkAPk pkbIkB pkbOpkB? aNone)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Upd liftM5Comp1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE
  pmrHstDec pmrTag finishAuthM5RecvKC evalRecvScheduleG3_7KC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckStSecb ckStIdx ckStCount ckStChal ckStMst ckStMk
  ckAtomMstE ckAtomRebuildShadowE
  sampleCkSendKC ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_roQuery ckSendArm_roRootQuery ckSendKindFinishC
  mkSendStTy mkSendShadowStTy mkStSecb mkStIdx mkStCount mkStSlots mkStMst mkStMk
  sampleCkG3_7KC sampleMkSendChalKC evalRecvScheduleMkChalKC
  mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_roQuery mkSendArm_roRootQuery mkSendKindFinishC)

/-! ## Section 1: Hoisted Send-Side `PrfChainKey` (`prfCkSend1KeyKindProgH`) -/

/-- Hoisted atomic state type for `ckSend`: `ckSendShadowStTy × shA`. -/
@[reducible, expose] def ckSendShadowStHTy : Ty pqAtomicSig :=
  .prod ckSendShadowStTy shA

/-- Hoisted shadow-updating counterpart of `finishPreparedSendCkKC`. -/
@[expose] def finishPreparedSendCkHC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSM5 idealShadowTy) :=
  bindV (queryPrim (.spqrInitSend 1024 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v sh)))
    fun sp =>
      letV (.fst (.snd (v sp))) fun salt? =>
      letV (.snd (.snd (v sp))) fun pqMsg =>
      bindV (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckPair)) (v salt?))) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (v pqMsg)) fun ad =>
      bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun aeadCt =>
      finishAuthM5SendNoPHC (v p) (.fst (v ckPair)) (.snd (v ckPair))
        (v salt?) (v pqMsg) (v mk) (v ad) (v aeadCt) (pmsMsgPlain (v p)) (v mst) (v sh)

/-- Hoisted legacy closed send handler for `ckSend`. -/
@[expose] def ckSendLegSendHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod ckSendStTy sendQTy) idealShadowTy]
      (.prod (.prod authRespTy ckSendStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (ckStSecb (v s)) fun secb =>
  letV (ckStIdx (v s)) fun idx =>
  letV (ckStCount (v s)) fun sc =>
  letV (ckStChal (v s)) fun chalP =>
  letV (ckStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  letV (ckStMk (v secb) (v idx) (v sc') (v chalP) (v mst)) fun sInc =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair aNone (v sInc)) (v sh)))
    (bindV (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) mst x) fun p? =>
     caseOptV (v p?)
       (.ret (.pair (.pair aNone (v sInc)) (v sh)))
       fun p =>
         bindV (sampleCkSendKC idx sc chalP p) fun ckPair =>
         bindV (finishPreparedSendCkHC p ckPair mst sh) fun res =>
         .ret (.pair (.pair (.fst (.fst (v res)))
           (ckStMk (v secb) (v idx) (v sc') (v chalP) (.snd (.fst (v res))))) (.snd (v res))))

/-- Hoisted legacy closed recv handler for `ckSend`. -/
@[expose] def ckSendLegRecvHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
      (.prod RSM5 idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  bindV (prepareAuthM5RecvHC true S K_on opk mst x sh) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair aNone (v mst)) (v sh)))
    fun p =>
      letV (m5Upd (v mst) (hyb := pmrHstDec (v p))) fun mstDec =>
      bindV (evalRecvScheduleG3_7KC K_on K_ro mstDec p) fun sr =>
      letV (pmrTag (v p)) fun tag =>
      bindV (finishAuthM5RecvKC true S K_on tag (v sr)) fun res =>
      .ret (.pair (v res) (v sh))

/-- Hoisted atomic `sendOPK`/`sendNoOPK` arm for `prfCkSend1KeyKindProgH`. -/
@[expose] def ckSendArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, ckSendShadowStHTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Hoisted atomic `recvOPK`/`recvNoOPK` arm for `prfCkSend1KeyKindProgH`. -/
@[expose] def ckSendArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, ckSendShadowStHTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk)
      (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
    (.bind (AuthM5KBase.syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))

/-- Hoisted per-query-kind atomic handler for `prfCkSend1KeyKindProgH`. -/
@[expose] def ckSendKindHandleCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)))
    (shadowArmC (ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u)))
    (shadowArmC (ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x)))
    (shadowArmC (ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x)))
    (ckSendArm_sendH S F true)
    (ckSendArm_sendH S F false)
    (ckSendArm_recvH S F true)
    (ckSendArm_recvH S F false)
    (shadowArmC (ckSendArm_roQuery S F))
    (shadowArmC (ckSendArm_roRootQuery S F))
    (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
    (shadowArmC (ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk)))

/-- Hoisted atomic init for `prfCkSend1KeyKindProgH`. -/
@[expose] def ckSendKindInitCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit ckSendShadowStHTy) :=
  shadowInitC (ckSendKindInitC S b) .nil

/-- Hoisted atomic finish for `prfCkSend1KeyKindProgH`. -/
@[expose] def ckSendKindFinishCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [ckSendShadowStHTy, .bool] .bool :=
  shadowFstC (ckSendKindFinishC S F)

/-- Hoisted shadow-indexed `CostedReduction` for M5 send-side `PrfChainKey` (`ckSend`). -/
@[expose] def prfCkSend1KeyKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool where
  σ      := ckSendShadowStHTy
  init   := ckSendKindInitCH S b
  handle := ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)
  finish := ckSendKindFinishCH S (AuthKindFuels.ofBudget S b)

/-! ## Section 2: Hoisted Send-Side `PrfMsgKeys` (`prfMkSend1KeyKindProgH`) -/

/-- Hoisted atomic state type for `mkSend`: `mkSendShadowStTy × shA`. -/
@[reducible, expose] def mkSendShadowStHTy : Ty pqAtomicSig :=
  .prod mkSendShadowStTy shA

/-- Hoisted shadow-updating counterpart of `finishPreparedSendMkChalKC`. -/
@[expose] def finishPreparedSendMkChalHC {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (B 32)) (ck1_1 : Var Γ₄ (B 32)) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ
      (.prod (.prod authRespTy mkSendStTy) idealShadowTy) :=
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  bindV (liftPrimComp (queryPrim (.spqrInitSend 1024 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair aNone
      (mkStMk (v secb) (v idx) (v sc') (v slots) (m5PersistPreparedSendE (v mst) (v p)))) (v sh)))
    fun sp =>
      letV (.fst (.snd (v sp))) fun salt? =>
      letV (.snd (.snd (v sp))) fun pqMsg =>
      letV (pmsIsIdeal (v p)) fun isId =>
      bindV (sampleMkSendChalKC idx sc isId mkSeed salt?) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (v pqMsg)) fun ad =>
      bindV (liftPrimComp (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p)))))) fun aeadCt =>
      bindV (liftPrimComp (finishAuthM5SendNoPHC (v p) (v mkSeed) (v ck1_1)
        (v salt?) (v pqMsg) (v mk) (v ad) (v aeadCt) (pmsMsgPlain (v p)) (v mst) (v sh))) fun rsh =>
      letV (.ite (v isId) (.cons (.pair (pmsSid (v p)) (v sc)) (v slots)) (v slots)) fun slots' =>
      .ret (.pair (.pair (.fst (.fst (v rsh)))
        (mkStMk (v secb) (v idx) (v sc') (v slots') (.snd (.fst (v rsh))))) (.snd (v rsh)))

/-- Hoisted legacy closed send handler for `mkSend`. -/
@[expose] def mkSendLegSendHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod mkSendStTy sendQTy) idealShadowTy]
      (.prod (.prod authRespTy mkSendStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  letV (mkStMk (v secb) (v idx) (v sc') (v slots) (v mst)) fun sInc =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair aNone (v sInc)) (v sh)))
    (bindV (liftPrimComp (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) mst x)) fun p? =>
     caseOptV (v p?)
       (.ret (.pair (.pair aNone (v sInc)) (v sh)))
       fun p =>
         letV (pmsIsIdeal (v p)) fun isId =>
         letV (pmsCk1_0 (v p)) fun ck0 =>
         bindV (liftPrimComp (sampleCkG3_7KC isId ck0)) fun ckPair =>
         letV (.fst (v ckPair)) fun mkSeed =>
         letV (.snd (v ckPair)) fun ck1_1 =>
         finishPreparedSendMkChalHC s p mkSeed ck1_1 sh)

/-- Hoisted legacy closed recv handler for `mkSend`. -/
@[expose] def mkSendLegRecvHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod mkSendStTy recvQTy) idealShadowTy]
      (.prod (.prod authRespTy mkSendStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  bindV (liftPrimComp (prepareAuthM5RecvHC true S K_on opk mst x sh)) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair aNone (v s)) (v sh)))
    fun p =>
      bindV (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p) fun sr =>
      letV (pmrTag (v p)) fun tag =>
      bindV (liftPrimComp (finishAuthM5RecvKC true S K_on tag (v sr))) fun res =>
      .ret (.pair (.pair (.fst (v res))
        (mkStMk (v secb) (v idx) (v sc) (v slots) (.snd (v res)))) (v sh))

/-- Hoisted atomic `sendOPK`/`sendNoOPK` arm for `prfMkSend1KeyKindProgH`. -/
@[expose] def mkSendArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface
      [authSendQAtomicTy, mkSendShadowStHTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Hoisted atomic `recvOPK`/`recvNoOPK` arm for `prfMkSend1KeyKindProgH`. -/
@[expose] def mkSendArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface
      [authRecvQAtomicTy, mkSendShadowStHTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStHTy) :=
  shadowBindC
    (liftM5Comp1 tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Hoisted per-query-kind atomic handler for `prfMkSend1KeyKindProgH`. -/
@[expose] def mkSendKindHandleCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface
      [mkSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R mkSendShadowStHTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)))
    (shadowArmC (mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u)))
    (shadowArmC (mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x)))
    (shadowArmC (mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x)))
    (mkSendArm_sendH S F true)
    (mkSendArm_sendH S F false)
    (mkSendArm_recvH S F true)
    (mkSendArm_recvH S F false)
    (shadowArmC (mkSendArm_roQuery S F))
    (shadowArmC (mkSendArm_roRootQuery S F))
    (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
    (shadowArmC (mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk)))

/-- Hoisted atomic init for `prfMkSend1KeyKindProgH`. -/
@[expose] def mkSendKindInitCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit mkSendShadowStHTy) :=
  shadowInitC (mkSendKindInitC S b) .nil

/-- Hoisted atomic finish for `prfMkSend1KeyKindProgH`. -/
@[expose] def mkSendKindFinishCH (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [mkSendShadowStHTy, .bool] .bool :=
  shadowFstC (mkSendKindFinishC S F)

/-- Hoisted shadow-indexed `CostedReduction` for M5 send-side `PrfMsgKeys` (`mkSend`). -/
@[expose] def prfMkSend1KeyKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool where
  σ      := mkSendShadowStHTy
  init   := mkSendKindInitCH S b
  handle := mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)
  finish := mkSendKindFinishCH S (AuthKindFuels.ofBudget S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
