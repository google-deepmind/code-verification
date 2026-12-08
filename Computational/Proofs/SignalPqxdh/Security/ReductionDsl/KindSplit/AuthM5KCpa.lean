/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import

/-!
# Kind-Split `ReductionDsl` Program for Audit M5 `AeadIndCpa` (`G4_fn → G5`)

Defines the shadow-indexed per-query-kind two-stage `pqAtomicOps` reduction
`aeadCpaM5_1KeyKindProg S b` matching `aeadCpaReductionAuthM5_1Key`
(`Computational/Proofs/SignalPqxdh/Security/Auth1KeyM5G4ToG5.lean`), with the target send slot
`idx` clamped to `min b.q_total S.N_send_tot` (no large-literal `.litNat S.N_*` constants in
`ReductionDsl` syntax) and shared `O(log cap)` AVL-shadowed `roQuery` / `roRootQuery` arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes authSpec authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface TwoStageCostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy tlAuthPrim aiAuthPrim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV eLet eCaseOpt
  litB bytesBeq natEq natLt isSomeE sameSaltKeyE firstMsgADE
  samplePrim queryPrim
  drKeyTy authRespTy sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase stUpd aNone hkdfRoC rootRoC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Base m5Upd m5SetBase m5Irc m5Mkc
  emptyAuthM5StateE dummyMsgKeysE iasAd iasAeadCt iasMsgPlainWire
  authM5AtomicTy authM5ShadowStTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy preparedM5SendToVal
  pmsUEntry pmsIsFresh pmsIsIdeal pmsBundle pmsM01 pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr
  pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalIdealRootCacheKC finishRecvG3_7TailKC
  finalizeAuthM5ClosedKC)
open _root_.Proofs.SignalPqxdh.Security (AuthM5CpaState AuthM5CpaPauseData)

/-! ## Section 1: CPA Metadata, Payload Types, Value Encoders, and Accessors -/

/-- CPA state metadata paired with `authM5ShadowStTy`: `(idx, (sendCount, secb))`. -/
abbrev m5CpaMetaTy : PT := .prod .nat (.prod .nat .bool)

/-- Atomic embedded CPA metadata type. -/
@[reducible, expose] def m5CpaMetaAtomTy : Ty pqAtomicSig := embedTy m5CpaMetaTy

/-- Full shadow-indexed state for `aeadCpaM5_1KeyKindProg`: `((mst, roBothAvl), (idx, (sendCount, secb)))`. -/
@[reducible, expose] def m5CpaShadowStTy : Ty pqAtomicSig :=
  .prod authM5ShadowStTy m5CpaMetaAtomTy

/-- Paused CPA payload type encoding `AuthM5CpaPauseData S`:
    `(p, (mkSeed, (ck1_1, (spqrSalt?, (pqRatchetMsg, ad)))))`. -/
abbrev m5CpaPayloadTy : PT :=
  .prod preparedM5SendTy
    (.prod (B 32)
      (.prod (B 32)
        (.prod (.opt (B 32))
          (.prod (B authMaxWireLen) (B 8318)))))

/-- Atomic embedded CPA pause payload type. -/
@[reducible, expose] def m5CpaPayloadAtomTy : Ty pqAtomicSig := embedTy m5CpaPayloadTy

/-- Legacy CPA challenge output tuple `(ad, (m0, m1))`. -/
abbrev m5CpaChOutLegTy : PT :=
  .prod (B 8318) (.prod (B authMaxMsgLen) (B authMaxMsgLen))

/-- Atomic CPA challenge output tuple `(ad, (m0, m1))`. -/
@[reducible, expose] def m5CpaChOutAtomTy : Ty pqAtomicSig :=
  .prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))

/-- Return type of `pqxdhOps` normal send/resume steps: `((resp, mst'), meta')`. -/
abbrev m5CpaResLegTy : PT := .prod RSM5 m5CpaMetaTy

/-- Return type of `pqxdhOps` pre-stage send step:
    `.inl ((resp, mst'), meta')` or `.inr ((ad, (m0, m1)), payload)` (state unchanged on pause). -/
abbrev m5CpaPreLegTy : PT := .sum m5CpaResLegTy (.prod m5CpaChOutLegTy m5CpaPayloadTy)

/-- Return type of `cpaM5KindHandlePreC`. -/
@[reducible, expose] def m5CpaPreAtomTy : Ty pqAtomicSig :=
  .sum (.prod authRespAtomicTy m5CpaShadowStTy)
    (.prod m5CpaChOutAtomTy (.prod m5CpaPayloadAtomTy m5CpaShadowStTy))

/-- Encodes `(idx, secb, s)` into `m5CpaMetaTy.denote`. -/
@[expose, simp] def m5CpaMetaToVal {S : Setup} (idx : ℕ) (secb : Bool)
    (s : AuthM5CpaState S) : m5CpaMetaTy.denote :=
  (idx, (s.sendCount, secb))

/-- Encodes `AuthM5CpaPauseData S` into `m5CpaPayloadTy.denote`. -/
@[expose, simp] def m5CpaPauseDataToVal {S : Setup} (pd : AuthM5CpaPauseData S) :
    m5CpaPayloadTy.denote :=
  (preparedM5SendToVal pd.p,
    (pd.mkSeed, (pd.ck1_1, (pd.spqrSalt?, (pd.pqRatchetMsg, pd.ad)))))

/-! ### `pqxdhOps` helpers & metadata accessors -/

@[expose, reducible] def cmIdx {Γ : List PT} (m : Expr pqxdhOps Γ m5CpaMetaTy) :
    Expr pqxdhOps Γ .nat := .fst m

@[expose, reducible] def cmSendCount {Γ : List PT} (m : Expr pqxdhOps Γ m5CpaMetaTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd m)

@[expose, reducible] def cmSecb {Γ : List PT} (m : Expr pqxdhOps Γ m5CpaMetaTy) :
    Expr pqxdhOps Γ .bool := .snd (.snd m)

@[expose, reducible] def cmIncSend {Γ : List PT} (m : Expr pqxdhOps Γ m5CpaMetaTy) :
    Expr pqxdhOps Γ m5CpaMetaTy :=
  .pair (cmIdx m) (.pair (.add (cmSendCount m) (.nat 1)) (cmSecb m))

/-- Pure `Expr` translation of `authM5EraseEvents` (clears `hasWonAuth` and all 4 auth event lists). -/
@[expose] def m5CpaEraseEventsE {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ authM5StateTy :=
  eLet m fun m =>
  eLet (m5Base (v m)) fun st =>
    m5SetBase (v m)
      (stUpd (v st) (hasWon := .bool false) (sOE := .nil) (sNE := .nil) (rOE := .nil) (rNE := .nil))

/-- Pure `Expr` translation of `Option.getD · []` on bounded bytes. -/
@[expose] def m5GetDBytesE {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w))) :
    Expr pqxdhOps Γ (B w) :=
  eCaseOpt o (litB w []) fun x => v x

/-! ## Section 2: `pqxdhOps` CPA Building Blocks -/

/-- `pqxdhOps` translation of `sampleCkCpaPrim`. -/
@[expose] def m5CpaSampleCkKC {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    Comp pqxdhOps pqPrimIface Γ (.prod (B 32) (B 32)) :=
  letV (.pair isIdeal ck1_0) fun p =>
  .ite (.fst (v p))
    (bindV (samplePrim .bytes32) fun ms =>
     bindV (samplePrim .bytes32) fun cn =>
     .ret (.pair (v ms) (v cn)))
    (bindV (queryPrim .chainKdfSeed (.snd (v p))) fun ms =>
     bindV (queryPrim .chainKdfNext (.snd (v p))) fun cn =>
     .ret (.pair (v ms) (v cn)))

/-- Clamped `pqxdhOps` translation of `evalAuthM5RecvScheduleForcedNonePrim`. -/
@[expose] def evalRecvScheduleForcedNoneKC (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ m5RecvSchedResTy :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     bindV (rootRoC K_ro st (.fst (.fst (v rDr))) (pmrDhR (v p))) fun rRk =>
     .ite (pmrIsUncorr (v p))
       (.ret (.pair .none
         (.pair (.snd (v rDr)) (.pair (.snd (v rRk)) (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))))
       (bindV (queryPrim .chainKdfSeed (.snd (.fst (v rRk)))) fun ms =>
        bindV (queryPrim .chainKdfNext (.snd (.fst (v rRk)))) fun c1 =>
        finishRecvG3_7TailKC (.fst (v rDr)) (.fst (.fst (v rRk))) (v ms) (v c1)
          (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
          (.snd (v rDr)) (.snd (v rRk)) (m5Irc (v mst)) (m5Mkc (v mst))))
    fun s =>
      .ite (pmrSameEph (v p))
        (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
            (.pair (.snd (.snd (iasDrKey (v s)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.pair .none
             (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
               (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))))
           fun sp =>
             .ite (.and (.and (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                 (bytesBeq 8318 (pmrAd (v p)) (iasAd (v s))))
                 (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (v s))))
               (.ret (.pair (.some (.pair (iasDrKey (v s))
                   (.pair (iasRk1 (v s)) (.pair (iasCk1_1 (v s)) (iasMsgPlainWire (v s))))))
                 (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))))
               (.ret (.pair .none
                 (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))))
        (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
         .ret (.pair .none
           (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
             (.pair (.snd (v rIrc)) (m5Mkc (v mst)))))))

/-- Clamped `pqxdhOps` translation of `cpaNormalStepPrim` on `.recvOPK` / `.recvNoOPK`. -/
@[expose] def m5CpaRecvKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  bindV (prepareAuthM5RecvKC false S K_on opk mst x) fun prep? =>
  caseOptV (v prep?) (.ret (.pair aNone (v mst))) fun prep =>
  letV (m5Upd (v mst) (hyb := pmrHstDec (v prep))) fun mstDec =>
  bindV (evalRecvScheduleForcedNoneKC K_on K_ro mstDec prep) fun sr =>
  letV (pmrTag (v prep)) fun tag =>
  bindV (finishAuthM5RecvKC false S K_on tag (v sr)) fun res =>
  .ret (.pair (.fst (v res)) (m5CpaEraseEventsE (.snd (v res))))

/-- Closed 1-argument wrapper around `m5CpaRecvKC` for `liftM5Comp1`. -/
@[expose] def m5CpaRecvClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy recvQTy] RSM5 :=
  letV (.fst (.var .zero)) fun mst =>
  letV (.snd (.var (.succ .zero))) fun x =>
  m5CpaRecvKC S K_on K_ro opk mst x

/-- `pqxdhOps` translation of `finishPreparedSendCpaNormalPrim` (for post-stage sends). -/
@[expose] def m5CpaFinishNormalSendKC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaResLegTy :=
  bindV (m5CpaSampleCkKC (pmsIsIdeal (v p)) (pmsCk1_0 (v p))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (cmIncSend (v metaV))))
    fun sp =>
      bindV (.ite (pmsIsIdeal (v p))
          (samplePrim .msgKeys80)
          (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckP)) (.fst (.snd (v sp)))))) fun mk =>
      letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
        (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
      bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
        (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun aeadCt =>
      letV (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
        (.fst (.snd (v sp))) (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt)
        (litB authMaxMsgLen []) (v mst)) fun rsm =>
      .ret (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm)))) (cmIncSend (v metaV)))

/-- `pqxdhOps` translation of the pre-stage send completion (pauses if `p.isFreshPeer && sendCount == idx`). -/
@[expose] def m5CpaFinishPreSendKC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaPreLegTy :=
  bindV (m5CpaSampleCkKC (pmsIsIdeal (v p)) (pmsCk1_0 (v p))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.inl (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (cmIncSend (v metaV)))))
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
         letV (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
           (.fst (.snd (v sp))) (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt)
           (litB authMaxMsgLen []) (v mst)) fun rsm =>
         .ret (.inl (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm)))) (cmIncSend (v metaV)))))

/-- Unified clamped `pqxdhOps` send handler for stage 1 (`cpaChooseStepPrim` on `.sendOPK`/`.sendNoOPK`).
    Because `sendCount == idx → decide (sendCount < idx) = false` and `sendCount ≠ idx →
    (isFreshPeer && (sendCount == idx)) = false`, a single `prepareAuthM5SendKC` call covers both
    the target slot and all non-target slots identically. -/
@[expose] def m5CpaSendPreKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaPreLegTy :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.inl (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))))) <|
  bindV (prepareAuthM5SendKC false S K_on K_ro opk
    (natLt (cmSendCount (v metaV)) (cmIdx (v metaV))) mst x) fun p? =>
  caseOptV (v p?)
    (.ret (.inl (.pair (.pair aNone (v mst)) (cmIncSend (v metaV))))) fun p =>
  m5CpaFinishPreSendKC p mst metaV

/-- Clamped `pqxdhOps` send handler for stage 2 (`cpaNormalStepPrim` on `.sendOPK`/`.sendNoOPK`). -/
@[expose] def m5CpaSendPostKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5CpaResLegTy :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair aNone (v mst)) (cmIncSend (v metaV)))) <|
  bindV (prepareAuthM5SendKC false S K_on K_ro opk
    (natLt (cmSendCount (v metaV)) (cmIdx (v metaV))) mst x) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair aNone (v mst)) (cmIncSend (v metaV)))) fun p =>
  m5CpaFinishNormalSendKC p mst metaV

/-- Closed 1-argument wrapper around `m5CpaSendPreKC` for `liftM5Comp1`. -/
@[expose] def m5CpaSendPreClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy] m5CpaPreLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  m5CpaSendPreKC S K_on K_ro opk mst metaV x

/-- Closed 1-argument wrapper around `m5CpaSendPostKC` for `liftM5Comp1`. -/
@[expose] def m5CpaSendPostClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy] m5CpaResLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  m5CpaSendPostKC S K_on K_ro opk mst metaV x

/-- Legacy `init` sampling clamped `idx ← samplePrim (.index (min qTot S.N_send_tot))` and `secb`. -/
@[expose] def m5CpaInitLegC (S : Setup) (qTot : ℕ) :
    Comp pqxdhOps pqPrimIface [.unit] (.prod .unit (.prod authM5StateTy m5CpaMetaTy)) :=
  bindV (samplePrim (.index (min qTot S.N_send_tot))) fun idx =>
  bindV (samplePrim .bool) fun secb =>
  .ret (.pair .unit (.pair (emptyAuthM5StateE (v secb)) (.pair (v idx) (.pair (.nat 0) (v secb)))))

/-- Legacy `chDone` returning `([], [], [])`, matching `runCpaChooseM5`'s `.done` output. -/
@[expose] def m5CpaChDoneLegC :
    Comp pqxdhOps pqPrimIface [.unit] m5CpaChOutLegTy :=
  .ret (.pair (litB 8318 []) (.pair (litB authMaxMsgLen []) (litB authMaxMsgLen [])))

/-- Legacy `resume` completing a paused fresh send with `ct?.getD []`, erasing events, and
    incrementing `sendCount`. Because `p.isFreshPeer = true → p.isIdealSend = true`, both RO caches
    in `p` equal `mst`'s caches verbatim, so `roBothAvl` stays invariant without re-syncing. -/
@[expose] def m5CpaResumeLegC :
    Comp pqxdhOps pqPrimIface
      [.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))]
      m5CpaResLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.fst (.snd (.var (.succ (.succ .zero))))) fun pd =>
  letV (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) fun ct? =>
  letV (m5GetDBytesE (v ct?)) fun aeadCt =>
  letV (.fst (v pd)) fun p =>
  letV (.fst (.snd (v pd))) fun mkSeed =>
  letV (.fst (.snd (.snd (v pd)))) fun ck1_1 =>
  letV (.fst (.snd (.snd (.snd (v pd))))) fun spqrSalt? =>
  letV (.fst (.snd (.snd (.snd (.snd (v pd)))))) fun pqMsg =>
  letV (.snd (.snd (.snd (.snd (.snd (v pd)))))) fun ad =>
  letV (finishAuthM5SendNoPE (v p) (v mkSeed) (v ck1_1) (v spqrSalt?) (v pqMsg)
    dummyMsgKeysE (v ad) (v aeadCt) (litB authMaxMsgLen []) (v mst)) fun rsm =>
  .ret (.pair (.pair (.fst (v rsm)) (m5CpaEraseEventsE (.snd (v rsm)))) (cmIncSend (v metaV)))

/-! ## Section 3: Shared Atomic Combinators and Stage Components -/

/-- Wraps an atomic `(R × m5CpaShadowStTy)` arm in `.inl` for `handlePre`. -/
@[expose] def cpaM5WrapInl {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy)) :
    Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ) m5CpaPreAtomTy :=
  .bind m (.ret (.inl .v0))

/-- Lifts a base M5 online handler (`m5InitPrin1KeyB`..`m5RegisterB`) to `m5CpaShadowStTy`,
    preserving `roBothAvl` and CPA metadata unchanged. -/
@[expose] def cpaM5BaseArmC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (embedTy arg :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (.fst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))

/-- `O(log cap)` atomic `.roQuery` arm on `m5CpaShadowStTy` (`checkAuth = false`). -/
@[expose] def cpaM5RoArmC (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (PB 192 :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  .bind (roM5ShadowArmC aiAuthPrim false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))

/-- `O(log cap)` atomic `.roRootQuery` arm on `m5CpaShadowStTy` (`checkAuth = false`). -/
@[expose] def cpaM5RoRootArmC (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  .bind (roRootM5ShadowArmC aiAuthPrim false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))

/-- Atomic `.recvOPK` / `.recvNoOPK` arm on `m5CpaShadowStTy` (with `O(log cap)` post-step AVL sync). -/
@[expose] def cpaM5RecvArmC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim (m5CpaRecvClosedKC S F.K_on F.K_ro opk)
      (.pair (.fst (.fst .v1)) .v0))
    (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3)))))

/-- Atomic pre-stage `.sendOPK` / `.sendNoOPK` arm on `m5CpaShadowStTy`. -/
@[expose] def cpaM5SendPreArmC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: m5CpaShadowStTy :: Γ) m5CpaPreAtomTy :=
  .bind (liftM5Comp1 tlAuthPrim (m5CpaSendPreClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (.caseSum .v0
      (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v3)))
        (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))

/-- Atomic post-stage `.sendOPK` / `.sendNoOPK` arm on `m5CpaShadowStTy`. -/
@[expose] def cpaM5SendPostArmC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim (m5CpaSendPostClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

/-! ## Section 4: Six Stage Components & `aeadCpaM5_1KeyKindProg` -/

@[expose] def cpaM5KindInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.unit] (.prod .unit m5CpaShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim (m5CpaInitLegC S b.q_total) .v0)
    (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0)))))

@[expose] def cpaM5KindHandlePreC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStTy, (authCodec S).Q] m5CpaPreAtomTy :=
  dispatchAuthQ (.var (.succ .zero))
    (cpaM5WrapInl (cpaM5BaseArmC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
    (cpaM5WrapInl (cpaM5BaseArmC (fun mst u => m5CorruptB false F.K_on mst u)))
    (cpaM5WrapInl (cpaM5BaseArmC (fun mst x => m5GenSpkB false F.K_on mst x)))
    (cpaM5WrapInl (cpaM5BaseArmC (fun mst x => m5GenOpkB false F.K_on mst x)))
    (cpaM5SendPreArmC S F true)
    (cpaM5SendPreArmC S F false)
    (cpaM5WrapInl (cpaM5RecvArmC S F true))
    (cpaM5WrapInl (cpaM5RecvArmC S F false))
    (cpaM5WrapInl (cpaM5RoArmC F.K_cap))
    (cpaM5WrapInl (cpaM5RoRootArmC F.K_cap))
    (.ret (.inl (.pair aNoneAtomicE .v1)))
    (cpaM5WrapInl (cpaM5BaseArmC (fun mst sk => m5RegisterB false mst sk)))

@[expose] def cpaM5KindChDoneC :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStTy, .bool] m5CpaChOutAtomTy :=
  liftM5Comp1 tlAuthPrim m5CpaChDoneLegC .unit

@[expose] def cpaM5KindResumeC (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface
      [m5CpaShadowStTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim m5CpaResumeLegC
      (.pair (.pair (.fst (.fst .v0)) (.snd .v0)) (.pair .v1 .v2)))
    (.ret (.pair (.fst (.fst .v0)) (.pair (.pair (.snd (.fst .v0)) (.snd (.fst .v1))) (.snd .v0))))

@[expose] def cpaM5KindHandlePostC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5CpaShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (cpaM5BaseArmC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
    (cpaM5BaseArmC (fun mst u => m5CorruptB false F.K_on mst u))
    (cpaM5BaseArmC (fun mst x => m5GenSpkB false F.K_on mst x))
    (cpaM5BaseArmC (fun mst x => m5GenOpkB false F.K_on mst x))
    (cpaM5SendPostArmC S F true)
    (cpaM5SendPostArmC S F false)
    (cpaM5RecvArmC S F true)
    (cpaM5RecvArmC S F false)
    (cpaM5RoArmC F.K_cap)
    (cpaM5RoRootArmC F.K_cap)
    (.ret (.pair aNoneAtomicE .v1))
    (cpaM5BaseArmC (fun mst sk => m5RegisterB false mst sk))

@[expose] def cpaM5KindFinishC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [m5CpaShadowStTy, .bool, .opt (PB authMaxWireLen)] .bool :=
  liftM5Comp1 tlAuthPrim (finalizeAuthM5ClosedKC false S F.K_on)
    (.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0)))))

/-- Kind-split Audit M5 `AeadIndCpa` reduction matching `aeadCpaReductionAuthM5_1Key`
    (with target send slot clamped to `min b.q_total S.N_send_tot`). -/
@[expose] def aeadCpaM5_1KeyKindProg (S : Setup) (b : QueryBudget) :
    TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      .unit .unit .bool
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.opt (PB authMaxWireLen)) .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ := m5CpaShadowStTy
    π := m5CpaPayloadAtomTy
    init := cpaM5KindInitC S b
    handlePre := cpaM5KindHandlePreC S F
    chDone := cpaM5KindChDoneC
    resume := cpaM5KindResumeC S
    handlePost := cpaM5KindHandlePostC S F
    finish := cpaM5KindFinishC S F }

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
