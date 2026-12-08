/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Kind-Split `ReductionDsl` Program for Audit M5 `AeadIndCpa` (`AuthM5KCpaH`)

Defines `aeadCpaM5_1KeyKindProgH S b`, the `pow8`-hoisted counterpart of `aeadCpaM5_1KeyKindProg S b`
using `AuthM5KBaseH.{prepareAuthM5SendHC, finishAuthM5SendNoPHC, prepareAuthM5RecvHC}` and the
`shA = embedTy idealShadowTy` shadow state via `AuthShadowWrapH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH

open _root_.SignalPqxdh (Setup QueryBudget authSpec authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp TwoStageCostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy tlAuthPrim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV litB natEq natLt isSomeE firstMsgADE
  samplePrim queryPrim
  idealShadowTy sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? aNone)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Upd dummyMsgKeysE
  syncM5ShadowRespC liftM5Comp1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsUEntry pmsIsFresh pmsIsIdeal pmsBundle pmsM01 pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE
  pmrHstDec pmrTag finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadTy m5CpaPayloadAtomTy m5CpaChOutLegTy m5CpaChOutAtomTy
  m5CpaResLegTy cmIdx cmSendCount cmIncSend m5CpaEraseEventsE m5GetDBytesE
  m5CpaSampleCkKC evalRecvScheduleForcedNoneKC
  cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC
  cpaM5KindInitC cpaM5KindChDoneC cpaM5KindFinishC)

/-! ## Section 1: Hoisted CPA State and Return Types -/

/-- Full hoisted shadow-indexed state for `aeadCpaM5_1KeyKindProgH`:
    `(((mst, roBothAvl), (idx, (sendCount, secb))), sh)`. -/
@[reducible, expose] def m5CpaShadowStHTy : Ty pqAtomicSig :=
  .prod m5CpaShadowStTy shA

/-- Return type of `pqxdhOps` hoisted normal send/resume steps: `(((resp, mst'), meta'), sh')`. -/
abbrev m5CpaResLegHTy : PT := .prod m5CpaResLegTy idealShadowTy

/-- Return type of `pqxdhOps` hoisted pre-stage send step:
    `.inl (((resp, mst'), meta'), sh')` or `.inr ((ad, (m0, m1)), payload)`. -/
abbrev m5CpaPreLegHTy : PT := .sum m5CpaResLegHTy (.prod m5CpaChOutLegTy m5CpaPayloadTy)

/-- Return type of `cpaM5KindHandlePreHC`. -/
@[reducible, expose] def m5CpaPreAtomHTy : Ty pqAtomicSig :=
  .sum (.prod authRespAtomicTy m5CpaShadowStHTy)
    (.prod m5CpaChOutAtomTy (.prod m5CpaPayloadAtomTy m5CpaShadowStHTy))

/-! ## Section 2: Hoisted `pqxdhOps` Subroutines -/

/-- Hoisted `pqxdhOps` recv step (`prepareAuthM5RecvHC` + `evalRecvScheduleForcedNoneKC` +
    `finishAuthM5RecvKC` + event erasure). -/
@[expose] def m5CpaRecvHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  bindV (prepareAuthM5RecvHC false S K_on opk mst x sh) fun prep? =>
  caseOptV (v prep?) (.ret (.pair aNone (v mst))) fun prep =>
  letV (m5Upd (v mst) (hyb := pmrHstDec (v prep))) fun mstDec =>
  bindV (evalRecvScheduleForcedNoneKC K_on K_ro mstDec prep) fun sr =>
  letV (pmrTag (v prep)) fun tag =>
  bindV (finishAuthM5RecvKC false S K_on tag (v sr)) fun res =>
  .ret (.pair (.fst (v res)) (m5CpaEraseEventsE (.snd (v res))))

/-- Closed 1-argument wrapper around `m5CpaRecvHC` for `liftM5Comp1`. -/
@[expose] def m5CpaRecvClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy recvQTy) idealShadowTy] RSM5 :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  m5CpaRecvHC S K_on K_ro opk mst x sh

/-- Hoisted `pqxdhOps` post-stage send completion threading `sh : idealShadowTy`. -/
@[expose] def m5CpaFinishNormalSendHC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaResLegHTy :=
  bindV (m5CpaSampleCkKC (pmsIsIdeal (v p)) (pmsCk1_0 (v p))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (cmIncSend (v metaV))) (v sh)))
    fun sp =>
      bindV (.ite (pmsIsIdeal (v p))
          (samplePrim .msgKeys80)
          (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckP)) (.fst (.snd (v sp)))))) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
      bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun aeadCt =>
      bindV (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
        (.fst (.snd (v sp))) (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt)
        (litB authMaxMsgLen []) (v mst) (v sh)) fun rsh =>
      .ret (.pair (.pair (.pair (.fst (.fst (v rsh))) (m5CpaEraseEventsE (.snd (.fst (v rsh)))))
        (cmIncSend (v metaV))) (.snd (v rsh)))

/-- Hoisted `pqxdhOps` pre-stage send completion threading `sh : idealShadowTy`. -/
@[expose] def m5CpaFinishPreSendHC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaPreLegHTy :=
  bindV (m5CpaSampleCkKC (pmsIsIdeal (v p)) (pmsCk1_0 (v p))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.inl (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (cmIncSend (v metaV))) (v sh))))
    fun sp =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
      .ite (.and (pmsIsFresh (v p)) (natEq (cmSendCount (v metaV)) (cmIdx (v metaV))))
        (.ret (.inr (.pair
          (.pair (v ad) (.pair (.fst (pmsM01 (v p))) (pmsMsgPlain (v p))))
          (.pair (v p) (.pair (.fst (v ckP)) (.pair (.snd (v ckP))
            (.pair (.fst (.snd (v sp))) (.pair (.snd (.snd (v sp))) (v ad)))))))))
        (bindV (.ite (pmsIsIdeal (v p))
            (samplePrim .msgKeys80)
            (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckP)) (.fst (.snd (v sp)))))) fun mk =>
         bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
           (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun aeadCt =>
         bindV (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
           (.fst (.snd (v sp))) (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt)
           (litB authMaxMsgLen []) (v mst) (v sh)) fun rsh =>
         .ret (.inl (.pair (.pair (.pair (.fst (.fst (v rsh))) (m5CpaEraseEventsE (.snd (.fst (v rsh)))))
           (cmIncSend (v metaV))) (.snd (v rsh)))))

/-- Hoisted `pqxdhOps` pre-stage send handler (`prepareAuthM5SendHC` + `m5CpaFinishPreSendHC`). -/
@[expose] def m5CpaSendPreHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaPreLegHTy :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.inl (.pair (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))) (v sh)))) <|
  bindV (prepareAuthM5SendHC false S K_on K_ro opk
    (natLt (cmSendCount (v metaV)) (cmIdx (v metaV))) mst x) fun p? =>
  caseOptV (v p?)
    (.ret (.inl (.pair (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))) (v sh)))) fun p =>
  m5CpaFinishPreSendHC p mst metaV sh

/-- Hoisted `pqxdhOps` post-stage send handler (`prepareAuthM5SendHC` + `m5CpaFinishNormalSendHC`). -/
@[expose] def m5CpaSendPostHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaResLegHTy :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))) (v sh))) <|
  bindV (prepareAuthM5SendHC false S K_on K_ro opk
    (natLt (cmSendCount (v metaV)) (cmIdx (v metaV))) mst x) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))) (v sh))) fun p =>
  m5CpaFinishNormalSendHC p mst metaV sh

/-- Closed 1-argument wrapper around `m5CpaSendPreHC` for `liftM5Comp1`. -/
@[expose] def m5CpaSendPreClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] m5CpaPreLegHTy :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  m5CpaSendPreHC S K_on K_ro opk mst metaV x sh

/-- Closed 1-argument wrapper around `m5CpaSendPostHC` for `liftM5Comp1`. -/
@[expose] def m5CpaSendPostClosedHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] m5CpaResLegHTy :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
  letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
  m5CpaSendPostHC S K_on K_ro opk mst metaV x sh

/-- Hoisted `resume` updating `sh : idealShadowTy` via `finishAuthM5SendNoPHC`. -/
@[expose] def m5CpaResumeLegHC :
    Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
        idealShadowTy]
      m5CpaResLegHTy :=
  letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
  letV (.snd (.fst (.fst (.var (.succ .zero))))) fun metaV =>
  letV (.fst (.snd (.fst (.var (.succ (.succ .zero)))))) fun pd =>
  letV (.snd (.snd (.fst (.var (.succ (.succ (.succ .zero))))))) fun ct? =>
  letV (.snd (.var (.succ (.succ (.succ (.succ .zero)))))) fun sh =>
  letV (m5GetDBytesE (v ct?)) fun aeadCt =>
  letV (.fst (v pd)) fun p =>
  letV (.fst (.snd (v pd))) fun mkSeed =>
  letV (.fst (.snd (.snd (v pd)))) fun ck1_1 =>
  letV (.fst (.snd (.snd (.snd (v pd))))) fun spqrSalt? =>
  letV (.fst (.snd (.snd (.snd (.snd (v pd)))))) fun pqMsg =>
  letV (.snd (.snd (.snd (.snd (.snd (v pd)))))) fun ad =>
  bindV (finishAuthM5SendNoPHC (v p) (v mkSeed) (v ck1_1) (v spqrSalt?) (v pqMsg)
    dummyMsgKeysE (v ad) (v aeadCt) (litB authMaxMsgLen []) (v mst) (v sh)) fun rsh =>
  .ret (.pair (.pair (.pair (.fst (.fst (v rsh))) (m5CpaEraseEventsE (.snd (.fst (v rsh)))))
    (cmIncSend (v metaV))) (.snd (v rsh)))

/-! ## Section 3: Hoisted Atomic Arms & Six Stage Components -/

/-- Wraps an atomic `(R × m5CpaShadowStHTy)` arm in `.inl` for `handlePre`. -/
@[expose] def cpaM5WrapInlH {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)) :
    Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ) m5CpaPreAtomHTy :=
  .bind m (.ret (.inl .v0))

/-- Hoisted atomic `.recvOPK` / `.recvNoOPK` arm on `m5CpaShadowStHTy` (`shadowBindC`). -/
@[expose] def cpaM5RecvArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy) :=
  shadowBindC (t := embedTy RSM5)
    (.bind (liftM5Comp1 tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) .v0) .v2))
      (.ret (.pair .v0 .v3)))
    (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3)))))

/-- Hoisted atomic post-stage `.sendOPK` / `.sendNoOPK` arm on `m5CpaShadowStHTy` (`shadowBindC`). -/
@[expose] def cpaM5SendPostArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy) :=
  shadowBindC (t := embedTy m5CpaResLegTy)
    (liftM5Comp1 tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

/-- Hoisted atomic pre-stage `.sendOPK` / `.sendNoOPK` arm on `m5CpaShadowStHTy`. -/
@[expose] def cpaM5SendPreArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) m5CpaPreAtomHTy :=
  .bind (liftM5Comp1 tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1)))
    (.caseSum .v0
      (.bind (syncM5ShadowRespC F.K_cap (.fst (.fst .v0)) (.snd (.fst (.fst .v3))))
        (.ret (.inl (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v1))) (.snd .v1))))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))

@[expose] def cpaM5KindInitHC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.unit] (.prod .unit m5CpaShadowStHTy) :=
  shadowInitC (sh := shA) (cpaM5KindInitC S b) .nil

@[expose] def cpaM5KindHandlePreHC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy :=
  dispatchAuthQ (.var (.succ .zero))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5CorruptB false F.K_on mst u))))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenSpkB false F.K_on mst x))))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenOpkB false F.K_on mst x))))
    (cpaM5SendPreArmHC S F true)
    (cpaM5SendPreArmHC S F false)
    (cpaM5WrapInlH (cpaM5RecvArmHC S F true))
    (cpaM5WrapInlH (cpaM5RecvArmHC S F false))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap)))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap)))
    (.ret (.inl (.pair aNoneAtomicE .v1)))
    (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst sk => m5RegisterB false mst sk))))

@[expose] def cpaM5KindChDoneHC :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStHTy, .bool] m5CpaChOutAtomTy :=
  shadowFstC (sh := shA) cpaM5KindChDoneC

@[expose] def cpaM5KindResumeHC (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface
      [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  .bind (liftM5Comp1 tlAuthPrim m5CpaResumeLegHC
      (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0)))
    (.ret (.pair (.fst (.fst (.fst .v0)))
      (.pair (.pair (.pair (.snd (.fst (.fst .v0))) (.snd (.fst (.fst .v1)))) (.snd (.fst .v0)))
        (.snd .v0))))

@[expose] def cpaM5KindHandlePostHC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
    (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5CorruptB false F.K_on mst u)))
    (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenSpkB false F.K_on mst x)))
    (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenOpkB false F.K_on mst x)))
    (cpaM5SendPostArmHC S F true)
    (cpaM5SendPostArmHC S F false)
    (cpaM5RecvArmHC S F true)
    (cpaM5RecvArmHC S F false)
    (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap))
    (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap))
    (.ret (.pair aNoneAtomicE .v1))
    (shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst sk => m5RegisterB false mst sk)))

@[expose] def cpaM5KindFinishHC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [m5CpaShadowStHTy, .bool, .opt (PB authMaxWireLen)] .bool :=
  shadowFstC (sh := shA) (cpaM5KindFinishC S F)

/-- Hoisted kind-split Audit M5 `AeadIndCpa` reduction matching `aeadCpaM5_1KeyKindProg`. -/
@[expose] def aeadCpaM5_1KeyKindProgH (S : Setup) (b : QueryBudget) :
    TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      .unit .unit .bool
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.opt (PB authMaxWireLen)) .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ := m5CpaShadowStHTy
    π := m5CpaPayloadAtomTy
    init := cpaM5KindInitHC S b
    handlePre := cpaM5KindHandlePreHC S F
    chDone := cpaM5KindChDoneHC
    resume := cpaM5KindResumeHC S
    handlePost := cpaM5KindHandlePostHC S F
    finish := cpaM5KindFinishHC S F }

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
