/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
public import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf  -- proof-setup: allow-public-import

/-!
# `RedQueriesIn` for the hoisted single-stage Auth PRF kind reductions (`PqQueriesInAuthPrfH`)

Untrusted, E8 lane A2. Mirrors `PqQueriesInAuthPrf` for the hoisted programs of `AuthCoreKArmsH`
(`prfCk1KeyKindProgH`, `prfMsgKeys1KeyKindProgH`, `prfHmac1KeyKindProgH`). The arms are restated
verbatim over the `AuthCoreKArmsH` arms; `qin_dispatchAuthQ`, `PAu`, `PMk` and `qin_pqh` are reused
from `PqQueriesInAuthPrf`. The only changed receive helper is `prepareAuthHybridRecvHC`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH

set_option autoImplicit false

open _root_.ReductionDsl
  (Ty Var Env Expr Comp Iface CostedReduction TwoStageCostedReduction
   pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy mapExpr mapComp exprRename compRename tlAuthPrim tlPrfMk tlPrfHmac
   aiAuthPrim aiPrfMk aiPrfHmac)
open _root_.SignalPqxdh (Setup QueryBudget authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (authHybridStateFixedTy prfCkStTy prfMkStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
   dispatchAuthQ initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
   aNoneAtomicE roFixedShadowArmC roRootFixedShadowArmC syncRoBothC syncFixedShadowRespC
   fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authCkRecvKB
  authCkSendKB authMkRecvPreKB authMkSendPreKB ckRebuildE hmPostRunC hmRecvKC hmSendKC
  liftAuthPrim1 liftPrfHmac1 liftPrfMk1 mkPostRunC prfCk1KeyKindProgH prfCkKindHandleC
  prfHmac1KeyKindProgH prfHmacKindHandleC prfMkKindHandleC prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqAuthPrimTC pqPrfMkTC pqPrfHmacTC)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ PAu PMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBindC shadowBind2C)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealShadowTy)

/-! ## 2. The handshake arms, restated -/

/-- The `sendArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckSendArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA)) :=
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

/-- The `recvArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckRecvArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA)) :=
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

section PrfHandles

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (v letV bindV caseSumV natEq aNone queryDeriveMk liftPrimComp prfMkStepPostHC)

/-- The `onlineArm preStep` local of `prfMkKindHandleC`, verbatim. -/
@[expose] def mkOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy → Var Γ₂ arg →
      Var Γ₃ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface
      [embedTy arg, .prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA)) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy prfMkStTy))
    (liftPrfMk1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun _bud =>
       letV (.snd (v s)) fun core =>
       bindV (liftPrimComp (preStep core x sh)) fun preSh =>
       letV (.fst (v preSh)) fun _pre =>
       letV (.snd (v preSh)) fun _sh1 =>
       mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
         (.succ .zero) .zero)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

/-- The `onlineArm preStep` local of `prfHmacKindHandleC`, verbatim. -/
@[expose] def hmOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy → Var Γ₄ arg →
      Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, .prod (.prod (embedTy hmStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy hmStTy) roBothAvlTy) shA)) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy))
    (liftPrfHmac1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun jt =>
       letV (.fst (.snd (v s))) fun fhst =>
       letV (.snd (.snd (v s))) fun mst =>
       bindV (liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

end PrfHandles

/-! ## 2b. Prim-level lemmas for the heavy receive helpers

The receive arms are too large for one walk; their shared prim-level helpers are proved once per
challenger lift (`PAu` for `tlAuthPrim`, `PMk` for `tlPrfMk`) and fed to the walker as lift lemmas. -/

section RecvHelpers

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext recvQTy authHybridStateTy recvFinishTagTy recvFinishResTy preKeyMsgTy preparedAuthRecvTy
   drKeyTy prfMkCoreTy authMkSaltCacheTy msgKeysTy prepareAuthHybridRecvHC recvFinishTagRunC
   finishAuthRecvCkC finishAuthRecvMkC finishRecvUnmatchedMkPreC)

variable {w : Nat} (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

theorem auH_prep (hw : 64 ≤ w) (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : QueriesIn (PAu w) (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_pqh hw
    [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

theorem mkH_prep (hw : 64 ≤ w) (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : QueriesIn (PMk w) (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_pqh hw
    [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

theorem auH_rft (hw : 64 ≤ w) (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy)
    [Ext Γ₁ Δ] : QueriesIn (PAu w) (recvFinishTagRunC S K tag res?) := by
  qin_pqh hw
    [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

theorem mkH_rft (hw : 64 ≤ w) (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy)
    [Ext Γ₁ Δ] : QueriesIn (PMk w) (recvFinishTagRunC S K tag res?) := by
  qin_pqh hw
    [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

theorem auH_finCk (hw : 64 ≤ w) (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn (PAu w) (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p) := by
  qin_pqh hw [auH_rft]

theorem mkH_finMk (hw : 64 ≤ w) (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn (PMk w) (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks) := by
  qin_pqh hw [mkH_rft]

theorem mkH_finUnm (hw : 64 ≤ w) (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy)
    (prep : Var Γ₃ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rSlot rc' : Expr pqxdhOps Δ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn (PMk w)
      (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc') := by
  qin_pqh hw [mkH_rft]

end RecvHelpers

/-! ## 3. `ck` -/

variable {w : Nat} (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

theorem ckH_send (hw : 64 ≤ w) (opk : Bool) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (ckSendArm S F opk) := by
  qin_pqa hw

theorem ckH_recv (hw : 64 ≤ w) (opk : Bool) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (ckRecvArm S F opk) := by
  qin_pqh hw [auH_prep, auH_rft, auH_finCk]

theorem ckH_handleC (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (prfCkKindHandleC S F) := by
  unfold prfCkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (ckH_send S F hw true) (ckH_send S F hw false)
    (ckH_recv S F hw true) (ckH_recv S F hw false) ?_ ?_ ?_ ?_ <;> qin_pqa hw

theorem ckH_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (prfCk1KeyKindProgH S b).init := by
  qin_pqa _hw

theorem ckH_finish (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (prfCk1KeyKindProgH S b).finish := by
  qin_pqa hw

theorem ckH_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthPrimTC.enc) (prfCk1KeyKindProgH S b) :=
  ⟨ckH_init S b hw, ckH_handleC S _ hw, ckH_finish S b hw⟩

/-! ## 4. `mk` -/

theorem mkH_sendT (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc)
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro true core x sh)) := by
  qin_pqa hw

theorem mkH_sendF (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc)
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro false core x sh)) := by
  qin_pqa hw

theorem mkH_recvT (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc)
      (mkOnlineArm S F (fun core x sh =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (authMkRecvPreKB S F.K_on F.K_ro true core x sh) fun r =>
        .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))) := by
  qin_pqh hw [mkH_prep, mkH_rft, mkH_finUnm,
    mkH_finMk]

theorem mkH_recvF (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc)
      (mkOnlineArm S F (fun core x sh =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (authMkRecvPreKB S F.K_on F.K_ro false core x sh) fun r =>
        .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))) := by
  qin_pqh hw [mkH_prep, mkH_rft, mkH_finUnm,
    mkH_finMk]

theorem mkH_handleC (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc) (prfMkKindHandleC S F) := by
  unfold prfMkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (mkH_sendT S F hw) (mkH_sendF S F hw)
    (mkH_recvT S F hw) (mkH_recvF S F hw) ?_ ?_ ?_ ?_ <;> qin_pqa hw

theorem mkH_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc) (prfMsgKeys1KeyKindProgH S b).init := by
  qin_pqa _hw

theorem mkH_finish (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfMkTC.enc) (prfMsgKeys1KeyKindProgH S b).finish := by
  qin_pqa hw

theorem mkH_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqPrfMkTC.enc) (prfMsgKeys1KeyKindProgH S b) :=
  ⟨mkH_init S b hw, mkH_handleC S _ hw, mkH_finish S b hw⟩

/-! ## 5. `int` (HMAC) -/

theorem hmH_sendT (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc)
      (hmOnlineArm S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_pqa hw

theorem hmH_sendF (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc)
      (hmOnlineArm S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_pqa hw

theorem hmH_recvT (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc)
      (hmOnlineArm S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_pqa hw

theorem hmH_recvF (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc)
      (hmOnlineArm S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_pqa hw

theorem hmH_handleC (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc) (prfHmacKindHandleC S F) := by
  unfold prfHmacKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hmH_sendT S F hw) (hmH_sendF S F hw)
    (hmH_recvT S F hw) (hmH_recvF S F hw) ?_ ?_ ?_ ?_ <;> qin_pqa hw

theorem hmH_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc) (prfHmac1KeyKindProgH S b).init := by
  qin_pqa _hw

theorem hmH_finish (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrfHmacTC.enc) (prfHmac1KeyKindProgH S b).finish := by
  qin_pqa hw

theorem hmH_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqPrfHmacTC.enc) (prfHmac1KeyKindProgH S b) :=
  ⟨hmH_init S b hw, hmH_handleC S _ hw, hmH_finish S b hw⟩

end Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
