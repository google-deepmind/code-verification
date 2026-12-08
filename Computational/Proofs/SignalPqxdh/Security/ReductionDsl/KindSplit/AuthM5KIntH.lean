/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Kind-Split `ReductionDsl` Program for Audit M5 3-Arm `PrfHmac` (`AuthM5KIntH`)

Defines `prfHmacM5_1KeyKindProgH S b`, the `pow8`-hoisted counterpart of `prfHmacM5_1KeyKindProg S b`
using `AuthM5KBaseH.{prepareAuthM5SendHC, finishAuthM5SendNoPHC, finishNonIdealSendHC,
finishUnifSendHC, prepareAuthM5RecvHC}` and the `shA = embedTy idealShadowTy` shadow state via
`AuthShadowWrapH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH

open _root_.SignalPqxdh (Setup QueryBudget authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy tlPrfHmac aiPrfHmac)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV
  catB widenB takeKB natEq natLt isSomeE sampleChal queryPrim liftPrimComp
  idealShadowTy sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? aNone firstMsgADE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  etmBodyE etmBody24E macInputE queryHmacEval hmEncPreC encPostC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 dummyMsgKeysE
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsDrKey pmsCk1_0
  pmsSpqrCoins pmsMsgPlain m5PersistPreparedSendE
  pmrTag finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armAStTy armSStTy armBStTy intArmStateTy intShadowStTy RSIntArm
  armAJt armASendKeys armASaltKeys armANextKey armAMuSt armAMk
  armSSIdx armSSendCount armSNonB2 armSForged armSMk
  armBJmk armBNonB2 armBBornMk armBTargetMk? armBForged armBMk
  bumpSendCountIfSE addNonB2IfSBAtomicE
  m5IntARecvSchedC m5IntSRecvSchedC m5IntBRecvSchedC
  prfHmacM5InitC m5IntBaseArmC prfHmacM5FinishC)

/-! ## Section 1: Hoisted State and Return Types -/

/-- Full hoisted shadow-indexed state for `prfHmacM5_1KeyKindProgH`:
    `(((mst, roBothAvl), armSt), sh)`. -/
@[reducible, expose] def intShadowStHTy : Ty pqAtomicSig :=
  .prod intShadowStTy shA

/-- Return type of `pqxdhOps` hoisted send step: `(((resp, mst'), arm'), sh')`. -/
abbrev RSIntArmH : PT := .prod RSIntArm idealShadowTy

/-! ## Section 2: Hoisted Send Tails (`pqxdhOps`) -/

section SendTailsH

variable {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

/-- Hoisted Branch-A post-prepare send tail threading `sh : idealShadowTy`. -/
@[expose] def m5IntASendTailHC (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ
      (.prod (.prod RSM5 armAStTy) idealShadowTy) :=
  .ite (pmsIsIdeal (v p))
    (bindV (sampleChal .bytes32) fun mkSeed =>
     bindV (sampleChal .bytes32) fun ck1_1 =>
     bindV (liftPrimComp (queryPrim (.spqrInitSend 32 authMaxWireLen)
       (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))))) fun sp? =>
     caseOptV (v sp?)
       (.ret (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v aSt)) (v sh)))
       fun sp =>
     letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
       (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
     letV (armANextKey (v aSt)) fun idx =>
     bindV (liftPrimComp (hmEncPreC K_on
       (.pair (armAJt (v aSt)) (.pair (v idx)
         (.pair (v ad) (.pair (pmsMsgPlain (v p)) (armAMuSt (v aSt)))))))) fun ep =>
     bindV (caseSumV (v ep)
         (fun res => .ret (v res))
         fun ctTag =>
           bindV (caseOptV (.snd (v ctTag))
               (queryHmacEval (macInputE (v ad)
                 (etmBodyE (widenB 8184 8 (.fst (.snd (.snd (.snd (.fst (v ctTag))))))))))
               fun t => .ret (v t)) fun t =>
           liftPrimComp (encPostC K_on (.pair (.fst (v ctTag)) (v t)))) fun ctSt =>
     caseOptV (.fst (v ctSt))
       (.ret (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p)))
         (armAMk (armAJt (v aSt)) (armASendKeys (v aSt)) (armASaltKeys (v aSt))
           (armANextKey (v aSt)) (.snd (v ctSt)))) (v sh)))
       fun aeadCt =>
         bindV (liftPrimComp (finishAuthM5SendNoPHC (v p) (v mkSeed) (v ck1_1)
           (.fst (.snd (v sp))) (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt)
           (pmsMsgPlain (v p)) (v mst) (v sh))) fun rsh =>
         .ret (.pair (.pair (.fst (v rsh))
           (armAMk (armAJt (v aSt)) (.cons (.pair (pmsSid (v p)) (v idx)) (armASendKeys (v aSt)))
             (armASaltKeys (v aSt)) (.add (v idx) (.nat 1)) (.snd (v ctSt)))) (.snd (v rsh))))
    (bindV (liftPrimComp (finishNonIdealSendHC p mst sh)) fun rsh =>
     .ret (.pair (.pair (.fst (v rsh)) (v aSt)) (.snd (v rsh))))

/-- Hoisted SendTag post-prepare send tail threading `sh : idealShadowTy`. -/
@[expose] def m5IntSSendTailHC (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ
      (.prod (.prod RSM5 armSStTy) idealShadowTy) :=
  letV (.ite (pmsIsIdeal (v p)) (armSNonB2 (v sSt))
      (.cons (.fst (pmsDrKey (v p))) (armSNonB2 (v sSt)))) fun nonB2' =>
  letV (.add (armSSendCount (v sSt)) (.nat 1)) fun sc' =>
  bindV (.ite (pmsIsIdeal (v p))
      (bindV (sampleChal .bytes32) fun ms =>
       bindV (sampleChal .bytes32) fun cn => .ret (.pair (v ms) (v cn)))
      (bindV (liftPrimComp (queryPrim .chainKdfSeed (pmsCk1_0 (v p)))) fun ms =>
       bindV (liftPrimComp (queryPrim .chainKdfNext (pmsCk1_0 (v p)))) fun cn =>
       .ret (.pair (v ms) (v cn)))) fun ckP =>
  bindV (liftPrimComp (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p)))
      (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))) (v sh)))
    fun sp =>
  letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
    (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
  .ite (pmsIsIdeal (v p))
    (bindV (sampleChal .msgKeys80) fun mk =>
     bindV (liftPrimComp (queryPrim (.aeadEnc 8318 authMaxMsgLen 8184)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p)))))) fun ct0 =>
     bindV (.ite (natLt (armSSendCount (v sSt)) (armSSIdx (v sSt)))
         (bindV (sampleChal .bytes32) fun t =>
          .ret (catB 8184 8 (etmBody24E (v ct0)) (takeKB 32 8 (v t))))
         (.ite (natEq (armSSendCount (v sSt)) (armSSIdx (v sSt)))
           (bindV (queryHmacEval (macInputE (v ad) (etmBodyE (widenB 8184 8 (v ct0))))) fun t =>
            .ret (catB 8184 8 (etmBody24E (v ct0)) (takeKB 32 8 (v t))))
           (.ret (widenB 8184 8 (v ct0))))) fun aeadCt =>
     bindV (liftPrimComp (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v aeadCt)
       (pmsMsgPlain (v p)) (v mst) (v sh))) fun rsh =>
     .ret (.pair (.pair (.fst (v rsh))
       (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))) (.snd (v rsh))))
    (bindV (liftPrimComp (queryPrim (.deriveMsgKeys 32)
       (.pair (.fst (v ckP)) (.fst (.snd (v sp)))))) fun mk =>
     bindV (liftPrimComp (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p)))))) fun ct =>
     bindV (liftPrimComp (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v ct)
       (pmsMsgPlain (v p)) (v mst) (v sh))) fun rsh =>
     .ret (.pair (.pair (.fst (v rsh))
       (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))) (.snd (v rsh))))

/-- Hoisted Branch-B post-prepare send tail calling `finishUnifSendHC` directly. -/
@[expose] def m5IntBSendTailHC (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod (.prod RSM5 armBStTy) idealShadowTy) :=
  letV (armBNonB2 (v bSt)) fun nb =>
  bindV (finishUnifSendHC p mst nb sh) fun rsh =>
  .ret (.pair (.pair (.fst (.fst (v rsh)))
    (armBMk (armBJmk (v bSt)) (.snd (.fst (v rsh))) (armBBornMk (v bSt))
      (armBTargetMk? (v bSt)) (armBForged (v bSt)))) (.snd (v rsh)))

end SendTailsH

/-! ## Section 3: Hoisted Factored Send and Recv (`pqxdhOps`) -/

/-- Unified hoisted 3-arm send handler (`prepareAuthM5SendHC` factored once per `opk`). -/
@[expose] def m5IntSendHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy] RSIntArmH :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun arm =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair (.pair aNone (v mst)) (bumpSendCountIfSE (v arm))) (v sh))) <|
  bindV (liftPrimComp (prepareAuthM5SendHC false S F.K_on F.K_ro opk (.bool false) mst x)) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair (.pair aNone (v mst)) (bumpSendCountIfSE (v arm))) (v sh))) fun p =>
  caseSumV (v arm)
    (fun aSt =>
      bindV (m5IntASendTailHC F.K_on p mst aSt sh) fun rsh =>
      .ret (.pair (.pair (.fst (.fst (v rsh))) (.inl (.snd (.fst (v rsh))))) (.snd (v rsh))))
    (fun sb => caseSumV (v sb)
      (fun sSt =>
        bindV (m5IntSSendTailHC p mst sSt sh) fun rsh =>
        .ret (.pair (.pair (.fst (.fst (v rsh))) (.inr (.inl (.snd (.fst (v rsh)))))) (.snd (v rsh))))
      (fun bSt =>
        bindV (liftPrimComp (m5IntBSendTailHC p mst bSt sh)) fun rsh =>
        .ret (.pair (.pair (.fst (.fst (v rsh))) (.inr (.inr (.snd (.fst (v rsh)))))) (.snd (v rsh)))))

/-- Unified hoisted 3-arm recv handler (`prepareAuthM5RecvHC` and `finishAuthM5RecvKC` factored once). -/
@[expose] def m5IntRecvHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy] RSIntArm :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun arm =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  bindV (liftPrimComp (prepareAuthM5RecvHC false S F.K_on opk mst x sh)) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair aNone (v mst)) (v arm))) fun p =>
  bindV (caseSumV (v arm)
      (fun aSt =>
        bindV (liftPrimComp (m5IntARecvSchedC F.K_on F.K_ro mst p aSt)) fun r =>
        .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
      (fun sb => caseSumV (v sb)
        (fun sSt =>
          bindV (liftPrimComp (m5IntSRecvSchedC F.K_on F.K_ro mst p sSt)) fun r =>
          .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
        (fun bSt =>
          bindV (m5IntBRecvSchedC F.K_on F.K_ro mst p bSt) fun r =>
          .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))) fun schedArm =>
  letV (pmrTag (v p)) fun fTag =>
  bindV (liftPrimComp (finishAuthM5RecvKC false S F.K_on fTag (.fst (v schedArm)))) fun rsm =>
  .ret (.pair (v rsm) (.snd (v schedArm)))

/-! ## Section 4: Hoisted Atomic Kind-Split `prfHmacM5_1KeyKindProgH` -/

@[expose] def prfHmacM5InitHC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit intShadowStHTy) :=
  shadowInitC (sh := shA) (prfHmacM5InitC S b) .nil

@[expose] def m5IntSendArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowBindC (t := embedTy RSIntArm)
    (liftM5Comp1 tlPrfHmac (m5IntSendHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

@[expose] def m5IntRecvArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowBindC (t := embedTy RSIntArm)
    (.bind (liftM5Comp1 tlPrfHmac (m5IntRecvHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
      (.ret (.pair .v0 .v3)))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

@[expose] def prfHmacM5HandleHC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
    (shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst u => m5CorruptB false F.K_on mst u)))
    (shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst x => m5GenSpkB false F.K_on mst x)))
    (shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst x => m5GenOpkB false F.K_on mst x)))
    (m5IntSendArmHC S F true)
    (m5IntSendArmHC S F false)
    (m5IntRecvArmHC S F true)
    (m5IntRecvArmHC S F false)
    (shadowArmC (sh := shA)
      (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
    (shadowArmC (sh := shA)
      (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))))
    (.ret (.pair aNoneAtomicE .v1))
    (shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst sk => m5RegisterB false mst sk)))

@[expose] def prfHmacM5FinishHC (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [intShadowStHTy, .bool] .bool :=
  shadowFstC (sh := shA) (prfHmacM5FinishC F)

/-- Hoisted kind-split Audit M5 3-arm `PrfHmac` `CostedReduction` matching `prfHmacM5_1KeyKindProg`. -/
@[expose] def prfHmacM5_1KeyKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ      := intShadowStHTy
    init   := prfHmacM5InitHC S b
    handle := prfHmacM5HandleHC S F
    finish := prfHmacM5FinishHC F }

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH
