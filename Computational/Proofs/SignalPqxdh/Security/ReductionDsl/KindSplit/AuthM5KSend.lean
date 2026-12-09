/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import

/-!
# Audit M5 Kind-Split `ReductionDsl` Programs for `ckSend` and `mkSend`

Defines the shadow-indexed per-query-kind `pqAtomicOps` `CostedReduction`s for the two
send-side Audit M5 PRF hops:
- `prfCkSend1KeyKindProg` (`pqAuthPrimIface`, targeting `prfCkSendReductionAuth1Key`),
- `prfMkSend1KeyKindProg` (`pqPrfMkIface`, targeting `prfMkSendReductionAuth1Key`).

Both sample their target send slot from `min b.q_total S.N_send_tot` (avoiding bare
`bits S.N_send_tot` terms in `size`) and reuse the shared `AuthM5KBase` send/recv/RO/finalize
blocks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend

open _root_.SignalPqxdh (Setup QueryBudget Bytes SessionId authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eFind
  natEq natLt sidEq isSomeE firstMsgADE saltBytesE sameSaltKeyE
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp
  sessionIdTy sessionIdToVal authRespTy sendQTy recvQTy msgKeysTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasMsgKeys
  asRoCache asRootRoCache aNone)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
  authRespAtomicTy aNoneAtomicE dispatchAuthQ syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 m5Base m5Irc m5Mkc m5Upd emptyAuthM5StateE
  authM5AtomicTy authM5ShadowStTy m5RoCacheE m5RootRoCacheE
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  m5RecvSchedResTy preparedM5RecvTy pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalMkSaltCacheKC evalRecvScheduleG3_7KC
  finalizeAuthM5ClosedKC)
open _root_.Proofs.SignalPqxdh.Security (AuthM5CkState AuthM5MkState)

/-! ## Section 1: Send-Side `PrfChainKey` (`prfCkSend1KeyKindProg`) -/

/-- Legacy state type for `ckSend`: `(secb, (idx, (sendCount, ((mkSeedChal, ck1_1Chal), mst))))`. -/
abbrev ckSendStTy : PT :=
  .prod .bool (.prod .nat (.prod .nat (.prod (.prod (B 32) (B 32)) authM5StateTy)))

/-- Shadow-indexed atomic state type for `ckSend`. -/
abbrev ckSendShadowStTy : Ty pqAtomicSig :=
  .prod (embedTy ckSendStTy) roBothAvlTy

@[expose, simp] def ckSendStToVal {S : Setup} (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes)
    (ckSt : AuthM5CkState S) : ckSendStTy.denote :=
  (secb, (idx, (ckSt.sendCount, (chal, authM5StateToVal ckSt.mst))))

@[expose, reducible] def ckStSecb {Γ : List PT} (s : Expr pqxdhOps Γ ckSendStTy) :
    Expr pqxdhOps Γ .bool := .fst s
@[expose, reducible] def ckStIdx {Γ : List PT} (s : Expr pqxdhOps Γ ckSendStTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd s)
@[expose, reducible] def ckStCount {Γ : List PT} (s : Expr pqxdhOps Γ ckSendStTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd (.snd s))
@[expose, reducible] def ckStChal {Γ : List PT} (s : Expr pqxdhOps Γ ckSendStTy) :
    Expr pqxdhOps Γ (.prod (B 32) (B 32)) := .fst (.snd (.snd (.snd s)))
@[expose, reducible] def ckStMst {Γ : List PT} (s : Expr pqxdhOps Γ ckSendStTy) :
    Expr pqxdhOps Γ authM5StateTy := .snd (.snd (.snd (.snd s)))

@[expose, reducible] def ckStMk {Γ : List PT}
    (secb : Expr pqxdhOps Γ .bool) (idx sc : Expr pqxdhOps Γ .nat)
    (chal : Expr pqxdhOps Γ (.prod (B 32) (B 32))) (mst : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ ckSendStTy :=
  .pair secb (.pair idx (.pair sc (.pair chal mst)))

@[expose, reducible] def ckAtomMstE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy ckSendStTy)) : Expr pqAtomicOps Γ authM5AtomicTy :=
  .snd (.snd (.snd (.snd sE)))

@[expose, reducible] def ckAtomSetMstE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy ckSendStTy))
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) : Expr pqAtomicOps Γ (embedTy ckSendStTy) :=
  .pair (.fst sE) (.pair (.fst (.snd sE))
    (.pair (.fst (.snd (.snd sE))) (.pair (.fst (.snd (.snd (.snd sE)))) mstE)))

@[expose, reducible] def ckAtomRebuildShadowE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy ckSendStTy))
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) : Expr pqAtomicOps Γ ckSendShadowStTy :=
  .pair (ckAtomSetMstE sE (.fst msE)) (.snd msE)

/-- `pqxdhOps` translation of `sampleCkSendPrim`. -/
@[expose] def sampleCkSendKC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod (B 32) (B 32)) :=
  .ite (pmsIsIdeal (v p))
    (.ite (natLt (v sc) (v idx))
      (bindV (samplePrim .bytes32) fun ms =>
       bindV (samplePrim .bytes32) fun cn =>
       .ret (.pair (v ms) (v cn)))
      (.ite (natEq (v sc) (v idx))
        (.ret (v chalP))
        (bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun ms =>
         bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun cn =>
         .ret (.pair (v ms) (v cn)))))
    (bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun ms =>
     bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun cn =>
     .ret (.pair (v ms) (v cn)))

/-- `pqxdhOps` translation of `finishPreparedSendCkPrim`. -/
@[expose] def finishPreparedSendCkKC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ RSM5 :=
  bindV (queryPrim (.spqrInitSend 1024 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair aNone (m5PersistPreparedSendE (v mst) (v p))))
    fun sp =>
      letV (.fst (.snd (v sp))) fun salt? =>
      letV (.snd (.snd (v sp))) fun pqMsg =>
      bindV (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckPair)) (v salt?))) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (v pqMsg)) fun ad =>
      bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun aeadCt =>
      .ret (finishAuthM5SendNoPE (v p) (.fst (v ckPair)) (.snd (v ckPair))
        (v salt?) (v pqMsg) (v mk) (v ad) (v aeadCt) (pmsMsgPlain (v p)) (v mst))

/-- Legacy closed send handler for `ckSend` (`opk = true` for `sendOPK`, `false` for `sendNoOPK`). -/
@[expose] def ckSendLegSendC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod ckSendStTy sendQTy] (.prod authRespTy ckSendStTy) :=
  letV (.fst (.var .zero)) fun s =>
  letV (.snd (.var (.succ .zero))) fun x =>
  letV (ckStSecb (v s)) fun secb =>
  letV (ckStIdx (v s)) fun idx =>
  letV (ckStCount (v s)) fun sc =>
  letV (ckStChal (v s)) fun chalP =>
  letV (ckStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  letV (ckStMk (v secb) (v idx) (v sc') (v chalP) (v mst)) fun sInc =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair aNone (v sInc)))
    (bindV (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) mst x) fun p? =>
     caseOptV (v p?)
       (.ret (.pair aNone (v sInc)))
       fun p =>
         bindV (sampleCkSendKC idx sc chalP p) fun ckPair =>
         bindV (finishPreparedSendCkKC p ckPair mst) fun res =>
         .ret (.pair (.fst (v res))
           (ckStMk (v secb) (v idx) (v sc') (v chalP) (.snd (v res)))))

/-- Legacy closed recv handler for `ckSend` (`opk = true` for `recvOPK`, `false` for `recvNoOPK`). -/
@[expose] def ckSendLegRecvC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy recvQTy] RSM5 :=
  letV (.fst (.var .zero)) fun mst =>
  letV (.snd (.var (.succ .zero))) fun x =>
  bindV (prepareAuthM5RecvKC true S K_on opk mst x) fun p? =>
  caseOptV (v p?)
    (.ret (.pair aNone (v mst)))
    fun p =>
      letV (m5Upd (v mst) (hyb := pmrHstDec (v p))) fun mstDec =>
      bindV (evalRecvScheduleG3_7KC K_on K_ro mstDec p) fun sr =>
      letV (pmrTag (v p)) fun tag =>
      finishAuthM5RecvKC true S K_on tag (v sr)

/-- Legacy clamped init for `ckSend`, sampling `idx` from `min K S.N_send_tot`. -/
@[expose] def ckSendInitDslK (S : Setup) (K : ℕ) :
    Comp pqxdhOps pqPrimIface [.prod (B 32) (B 32)] (.prod .unit ckSendStTy) :=
  bindV (samplePrim (.index (min K S.N_send_tot))) fun idx =>
  bindV (samplePrim .bool) fun secb =>
  .ret (.pair .unit
    (ckStMk (v secb) (v idx) (.nat 0) (.var (.succ (.succ .zero))) (emptyAuthM5StateE (v secb))))

/-- Atomic shadow-indexed init for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendKindInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit ckSendShadowStTy) :=
  .bind (mapComp tlAuthPrim (ckSendInitDslK S b.q_total))
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))

/-- Pure `O(log cap)` post-step shadow sync on `(authRespAtomicTy × embedTy ckSendStTy)`. -/
@[expose] def syncCkSendShadowRespC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy ckSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps pqAuthPrimIface Γ (.prod authRespAtomicTy ckSendShadowStTy) :=
  .bind (.ret (.pair rsE roBothE))
    (.bind (syncRoBothC cap
        (m5RoCacheE (ckAtomMstE (.snd (.fst .v0))))
        (m5RootRoCacheE (ckAtomMstE (.snd (.fst .v0))))
        (.snd .v0))
      (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))

/-- Lifts a base M5 handler (preserving RO caches) onto `ckSendShadowStTy`. -/
@[expose] def ckSendBaseArmC (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqAuthPrimIface
      [embedTy arg, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (ckAtomMstE (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0)
      (.pair (ckAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2))))

/-- Atomic `sendOPK`/`sendNoOPK` arm for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendArm_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim (ckSendLegSendC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
    (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Atomic `recvOPK`/`recvNoOPK` arm for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendArm_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim (ckSendLegRecvC S F.K_on F.K_ro opk)
      (.pair (ckAtomMstE (.fst .v1)) .v0))
    (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))

/-- Atomic `roQuery` arm (`O(log cap)`) for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendArm_roQuery (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [PB 192, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  .bind (roM5ShadowArmC aiAuthPrim true F.K_cap (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))

/-- Atomic `roRootQuery` arm (`O(log cap)`) for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendArm_roRootQuery (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  .bind (roRootM5ShadowArmC aiAuthPrim true F.K_cap (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))

/-- Per-query-kind atomic handler for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendKindHandleC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [ckSendShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
    (ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
    (ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
    (ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
    (ckSendArm_send S F true)
    (ckSendArm_send S F false)
    (ckSendArm_recv S F true)
    (ckSendArm_recv S F false)
    (ckSendArm_roQuery S F)
    (ckSendArm_roRootQuery S F)
    (.ret (.pair aNoneAtomicE .v1))
    (ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))

/-- Atomic finish for `prfCkSend1KeyKindProg`. -/
@[expose] def ckSendKindFinishC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [ckSendShadowStTy, .bool] .bool :=
  liftM5Comp1 tlAuthPrim (finalizeAuthM5ClosedKC true S F.K_on)
    (.pair (ckAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))

/-- Shadow-indexed per-query-kind `CostedReduction` for the M5 send-side `PrfChainKey` hop. -/
@[expose] def prfCkSend1KeyKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool where
  σ      := ckSendShadowStTy
  init   := ckSendKindInitC S b
  handle := ckSendKindHandleC S (AuthKindFuels.ofBudget S b)
  finish := ckSendKindFinishC S (AuthKindFuels.ofBudget S b)

/-! ## Section 2: Send-Side `PrfMsgKeys` (`prfMkSend1KeyKindProg`) -/

/-- `slotOfSid` table type `(SessionId S × ℕ)` in `pqSig`. -/
abbrev slotOfSidTy : PT := .list (.prod sessionIdTy .nat)

/-- Legacy state type for `mkSend`: `(secb, (idx, (sendCount, (slotOfSid, mst))))`. -/
abbrev mkSendStTy : PT :=
  .prod .bool (.prod .nat (.prod .nat (.prod slotOfSidTy authM5StateTy)))

/-- Shadow-indexed atomic state type for `mkSend`. -/
abbrev mkSendShadowStTy : Ty pqAtomicSig :=
  .prod (embedTy mkSendStTy) roBothAvlTy

@[expose, simp] def slotOfSidToVal {S : Setup} (tbl : List (SessionId S × ℕ)) :
    slotOfSidTy.denote :=
  tbl.map (fun (sid, c) => (sessionIdToVal sid, c))

@[expose, simp] def mkSendStToVal {S : Setup} (secb : Bool) (idx : ℕ)
    (mkSt : AuthM5MkState S) : mkSendStTy.denote :=
  (secb, (idx, (mkSt.sendCount, (slotOfSidToVal mkSt.slotOfSid, authM5StateToVal mkSt.mst))))

@[expose, reducible] def mkStSecb {Γ : List PT} (s : Expr pqxdhOps Γ mkSendStTy) :
    Expr pqxdhOps Γ .bool := .fst s
@[expose, reducible] def mkStIdx {Γ : List PT} (s : Expr pqxdhOps Γ mkSendStTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd s)
@[expose, reducible] def mkStCount {Γ : List PT} (s : Expr pqxdhOps Γ mkSendStTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd (.snd s))
@[expose, reducible] def mkStSlots {Γ : List PT} (s : Expr pqxdhOps Γ mkSendStTy) :
    Expr pqxdhOps Γ slotOfSidTy := .fst (.snd (.snd (.snd s)))
@[expose, reducible] def mkStMst {Γ : List PT} (s : Expr pqxdhOps Γ mkSendStTy) :
    Expr pqxdhOps Γ authM5StateTy := .snd (.snd (.snd (.snd s)))

@[expose, reducible] def mkStMk {Γ : List PT}
    (secb : Expr pqxdhOps Γ .bool) (idx sc : Expr pqxdhOps Γ .nat)
    (slots : Expr pqxdhOps Γ slotOfSidTy) (mst : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ mkSendStTy :=
  .pair secb (.pair idx (.pair sc (.pair slots mst)))

@[expose, reducible] def mkAtomMstE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy mkSendStTy)) : Expr pqAtomicOps Γ authM5AtomicTy :=
  .snd (.snd (.snd (.snd sE)))

@[expose, reducible] def mkAtomSetMstE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy mkSendStTy))
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) : Expr pqAtomicOps Γ (embedTy mkSendStTy) :=
  .pair (.fst sE) (.pair (.fst (.snd sE))
    (.pair (.fst (.snd (.snd sE))) (.pair (.fst (.snd (.snd (.snd sE)))) mstE)))

@[expose, reducible] def mkAtomRebuildShadowE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy mkSendStTy))
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) : Expr pqAtomicOps Γ mkSendShadowStTy :=
  .pair (mkAtomSetMstE sE (.fst msE)) (.snd msE)

/-- `pqxdhOps` translation of `sampleCkG3_7Prim`. -/
@[expose] def sampleCkG3_7KC {Γ₁ Γ₂ Δ : List PT}
    (isIdeal : Var Γ₁ .bool) (ck1_0 : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod (B 32) (B 32)) :=
  .ite (v isIdeal)
    (bindV (samplePrim .bytes32) fun ms =>
     bindV (samplePrim .bytes32) fun cn =>
     .ret (.pair (v ms) (v cn)))
    (bindV (queryPrim .chainKdfSeed (v ck1_0)) fun ms =>
     bindV (queryPrim .chainKdfNext (v ck1_0)) fun cn =>
     .ret (.pair (v ms) (v cn)))

/-- `pqxdhOps` translation of `sampleMkSendChal` over `pqPrfMkIface`. -/
@[expose] def sampleMkSendChalKC {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (isIdeal : Var Γ₃ .bool)
    (mkSeed : Var Γ₄ (B 32)) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ msgKeysTy :=
  .ite (v isIdeal)
    (.ite (natLt (v sc) (v idx))
      (sampleChal .msgKeys80)
      (.ite (natEq (v sc) (v idx))
        (queryDeriveMk (v salt?))
        (liftPrimComp (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (v salt?))))))
    (liftPrimComp (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (v salt?))))

/-- `pqxdhOps` translation of `finishPreparedSendMkChal` over `pqPrfMkIface`. -/
@[expose] def finishPreparedSendMkChalKC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (B 32)) (ck1_1 : Var Γ₄ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ (.prod authRespTy mkSendStTy) :=
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  bindV (liftPrimComp (queryPrim (.spqrInitSend 1024 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair aNone
      (mkStMk (v secb) (v idx) (v sc') (v slots) (m5PersistPreparedSendE (v mst) (v p)))))
    fun sp =>
      letV (.fst (.snd (v sp))) fun salt? =>
      letV (.snd (.snd (v sp))) fun pqMsg =>
      letV (pmsIsIdeal (v p)) fun isId =>
      bindV (sampleMkSendChalKC idx sc isId mkSeed salt?) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (v pqMsg)) fun ad =>
      bindV (liftPrimComp (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p)))))) fun aeadCt =>
      letV (finishAuthM5SendNoPE (v p) (v mkSeed) (v ck1_1)
        (v salt?) (v pqMsg) (v mk) (v ad) (v aeadCt) (pmsMsgPlain (v p)) (v mst)) fun res =>
      letV (.ite (v isId) (.cons (.pair (pmsSid (v p)) (v sc)) (v slots)) (v slots)) fun slots' =>
      .ret (.pair (.fst (v res))
        (mkStMk (v secb) (v idx) (v sc') (v slots') (.snd (v res))))

/-- `pqxdhOps` translation of `evalTypeAMkChal` over `pqPrfMkIface`. -/
@[expose] def evalTypeAMkChalKC (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (sess : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ
      (.prod msgKeysTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5MkSaltCacheTy) :=
  caseOptV (eFind K_on (v slots) fun e => sidEq (.fst (v e)) (iasSid (v sess)))
    (bindV (liftPrimComp (queryPrim (.deriveMsgKeys 32)
        (.pair (iasMkSeed (v sess)) (v salt?)))) fun mk =>
     .ret (.pair (v mk) (m5Mkc (v mst))))
    fun slotPair =>
      letV (.snd (v slotPair)) fun c =>
      .ite (natLt (v c) (v idx))
        (.ite (sameSaltKeyE (v salt?) (iasSpqrSalt? (v sess)))
          (.ret (.pair (iasMsgKeys (v sess)) (m5Mkc (v mst))))
          (liftPrimComp (evalMkSaltCacheKC K_on (m5Mkc (v mst)) (iasSid (v sess))
            (saltBytesE (v salt?)))))
        (.ite (natEq (v c) (v idx))
          (bindV (queryDeriveMk (v salt?)) fun mk =>
           .ret (.pair (v mk) (m5Mkc (v mst))))
          (bindV (liftPrimComp (queryPrim (.deriveMsgKeys 32)
              (.pair (iasMkSeed (v sess)) (v salt?)))) fun mk =>
           .ret (.pair (v mk) (m5Mkc (v mst)))))

/-- `pqxdhOps` translation of `evalTypeARecvMkChal` over `pqPrfMkIface`. -/
@[expose] def evalTypeARecvMkChalKC (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (p : Var Γ₄ preparedM5RecvTy)
    (sess : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ m5RecvSchedResTy :=
  letV (m5Base (v mst)) fun st =>
  bindV (liftPrimComp (queryPrim (.spqrInitRecv 32 authMaxWireLen)
    (.pair (.snd (.snd (iasDrKey (v sess)))) (pkmPqRatchetMsg (pmrMsg (v p)))))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair .none (.pair (asRoCache (v st))
      (.pair (asRootRoCache (v st)) (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))))
    fun sp =>
      letV (.snd (v sp)) fun salt? =>
      bindV (evalTypeAMkChalKC K_on idx slots mst sess salt?) fun mkPair =>
      bindV (liftPrimComp (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
        (.pair (.fst (v mkPair)) (.pair (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p))))))) fun pt? =>
      caseOptV (v pt?)
        (.ret (.pair .none (.pair (asRoCache (v st))
          (.pair (asRootRoCache (v st)) (.pair (m5Irc (v mst)) (.snd (v mkPair)))))))
        fun pt =>
          .ret (.pair (.some (.pair (iasDrKey (v sess))
              (.pair (iasRk1 (v sess)) (.pair (iasCk1_1 (v sess)) (v pt)))))
            (.pair (asRoCache (v st))
              (.pair (asRootRoCache (v st)) (.pair (m5Irc (v mst)) (.snd (v mkPair))))))

/-- `pqxdhOps` translation of `evalAuthM5RecvScheduleMkChal` over `pqPrfMkIface`. -/
@[expose] def evalRecvScheduleMkChalKC (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (p : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ m5RecvSchedResTy :=
  letV (m5Upd (v mst) (hyb := pmrHstDec (v p))) fun mstDec =>
  caseOptV (pmrMatched? (v p))
    (liftPrimComp (evalRecvScheduleG3_7KC K_on K_ro mstDec p))
    fun sess =>
      .ite (pmrSameEph (v p))
        (evalTypeARecvMkChalKC K_on idx slots mst p sess)
        (liftPrimComp (evalRecvScheduleG3_7KC K_on K_ro mstDec p))

/-- Legacy closed send handler for `mkSend`. -/
@[expose] def mkSendLegSendC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod mkSendStTy sendQTy] (.prod authRespTy mkSendStTy) :=
  letV (.fst (.var .zero)) fun s =>
  letV (.snd (.var (.succ .zero))) fun x =>
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  letV (.add (v sc) (.nat 1)) fun sc' =>
  letV (mkStMk (v secb) (v idx) (v sc') (v slots) (v mst)) fun sInc =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair aNone (v sInc)))
    (bindV (liftPrimComp (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) mst x)) fun p? =>
     caseOptV (v p?)
       (.ret (.pair aNone (v sInc)))
       fun p =>
         letV (pmsIsIdeal (v p)) fun isId =>
         letV (pmsCk1_0 (v p)) fun ck0 =>
         bindV (liftPrimComp (sampleCkG3_7KC isId ck0)) fun ckPair =>
         letV (.fst (v ckPair)) fun mkSeed =>
         letV (.snd (v ckPair)) fun ck1_1 =>
         finishPreparedSendMkChalKC s p mkSeed ck1_1)

/-- Legacy closed recv handler for `mkSend`. -/
@[expose] def mkSendLegRecvC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod mkSendStTy recvQTy] (.prod authRespTy mkSendStTy) :=
  letV (.fst (.var .zero)) fun s =>
  letV (.snd (.var (.succ .zero))) fun x =>
  letV (mkStSecb (v s)) fun secb =>
  letV (mkStIdx (v s)) fun idx =>
  letV (mkStCount (v s)) fun sc =>
  letV (mkStSlots (v s)) fun slots =>
  letV (mkStMst (v s)) fun mst =>
  bindV (liftPrimComp (prepareAuthM5RecvKC true S K_on opk mst x)) fun p? =>
  caseOptV (v p?)
    (.ret (.pair aNone (v s)))
    fun p =>
      bindV (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p) fun sr =>
      letV (pmrTag (v p)) fun tag =>
      bindV (liftPrimComp (finishAuthM5RecvKC true S K_on tag (v sr))) fun res =>
      .ret (.pair (.fst (v res))
        (mkStMk (v secb) (v idx) (v sc) (v slots) (.snd (v res))))

/-- Legacy clamped init for `mkSend`, sampling `idx` from `min K S.N_send_tot`. -/
@[expose] def mkSendInitDslK (S : Setup) (K : ℕ) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [.unit] (.prod .unit mkSendStTy) :=
  bindV (sampleChal (.index (min K S.N_send_tot))) fun idx =>
  bindV (sampleChal .bool) fun secb =>
  .ret (.pair .unit
    (mkStMk (v secb) (v idx) (.nat 0) .nil (emptyAuthM5StateE (v secb))))

/-- Atomic shadow-indexed init for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendKindInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit mkSendShadowStTy) :=
  .bind (mapComp tlPrfMk (mkSendInitDslK S b.q_total))
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))

/-- Pure `O(log cap)` post-step shadow sync on `(authRespAtomicTy × embedTy mkSendStTy)`. -/
@[expose] def syncMkSendShadowRespC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps pqPrfMkIface Γ (.prod authRespAtomicTy mkSendShadowStTy) :=
  .bind (.ret (.pair rsE roBothE))
    (.bind (syncRoBothC cap
        (m5RoCacheE (mkAtomMstE (.snd (.fst .v0))))
        (m5RootRoCacheE (mkAtomMstE (.snd (.fst .v0))))
        (.snd .v0))
      (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))

/-- Lifts a base M5 handler (preserving RO caches) onto `mkSendShadowStTy`. -/
@[expose] def mkSendBaseArmC (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqPrfMkIface
      [embedTy arg, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  .bind (liftM5PrimChal1 tlPrfMk
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (mkAtomMstE (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0)
      (.pair (mkAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2))))

/-- Atomic `sendOPK`/`sendNoOPK` arm for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendArm_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface
      [authSendQAtomicTy, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  .bind (liftM5Comp1 tlPrfMk (mkSendLegSendC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Atomic `recvOPK`/`recvNoOPK` arm for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendArm_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfMkIface
      [authRecvQAtomicTy, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  .bind (liftM5Comp1 tlPrfMk (mkSendLegRecvC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))

/-- Atomic `roQuery` arm (`O(log cap)`) for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendArm_roQuery (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface
      [PB 192, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  .bind (roM5ShadowArmC aiPrfMk true F.K_cap (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkAtomRebuildShadowE (.fst .v2) (.snd .v0))))

/-- Atomic `roRootQuery` arm (`O(log cap)`) for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendArm_roRootQuery (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface
      [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  .bind (roRootM5ShadowArmC aiPrfMk true F.K_cap (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkAtomRebuildShadowE (.fst .v2) (.snd .v0))))

/-- Per-query-kind atomic handler for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendKindHandleC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface
      [mkSendShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R mkSendShadowStTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
    (mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
    (mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
    (mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
    (mkSendArm_send S F true)
    (mkSendArm_send S F false)
    (mkSendArm_recv S F true)
    (mkSendArm_recv S F false)
    (mkSendArm_roQuery S F)
    (mkSendArm_roRootQuery S F)
    (.ret (.pair aNoneAtomicE .v1))
    (mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))

/-- Atomic finish for `prfMkSend1KeyKindProg`. -/
@[expose] def mkSendKindFinishC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [mkSendShadowStTy, .bool] .bool :=
  liftM5PrimChal1 tlPrfMk (finalizeAuthM5ClosedKC true S F.K_on)
    (.pair (mkAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))

/-- Shadow-indexed per-query-kind `CostedReduction` for the M5 send-side `PrfMsgKeys` hop. -/
@[expose] def prfMkSend1KeyKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool where
  σ      := mkSendShadowStTy
  init   := mkSendKindInitC S b
  handle := mkSendKindHandleC S (AuthKindFuels.ofBudget S b)
  finish := mkSendKindFinishC S (AuthKindFuels.ofBudget S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
