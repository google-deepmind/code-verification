/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacDsl -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacEnc -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import

/-!
# Audit M5 Kind-Split `ReductionDsl` Program for 3-Arm `prfHmacReductionAuthM5`

Defines `prfHmacM5_1KeyKindProg S b : CostedReduction pqAtomicOps pqPrfHmacIface ...`, the
kind-split AVL-shadowed `ReductionDsl` reduction multiplexing all three Audit M5 HMAC-PRF arms
under a single clamped target slot index `idx ← sampleChal (.index (M_A + M_S + M_B))`
(`M_A = min b.q_total S.N_sess_tot`, `M_S = min b.q_total S.N_send_tot`,
`M_B = min b.q_total S.N_recv_tot`):
1. Branch A (`idx < M_A`): `prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)`
2. SendTag (`M_A ≤ idx < M_A + M_S`): `prfHmacSendTagArm S (idx - M_A) A.1`
3. Branch B (`M_A + M_S ≤ idx`): `prfHmacBArm S (idx - M_A - M_S) A.1`

Shared M5 state (`authM5ShadowStTy`), base handlers (`initPrin`, `corruptIK`, `genSPK`, `genOPK`,
`registerKey`, `revealDhSecrets`), `O(log cap)` AVL shadow RO arms (`roM5ShadowArmC`,
`roRootM5ShadowArmC`), and `prepareAuthM5SendKC` / `prepareAuthM5RecvKC` / `finishAuthM5RecvKC`
are factored once outside the 3-way arm dispatch.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse SessionId
  authSpec authMaxMsgLen authMaxWireLen authMaxAdLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy tlPrfHmac aiPrfHmac mapComp)
open _root_.SignalPqxdh.Security (PrfHmacMuState)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5MuAState AuthM5MonBState AuthM5PrfBState BKey MkKey)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV
  eLet eCaseOpt eCaseSum eFind eAny eMap litB bytesLen bytesBeq catB widenB takeKB
  natEq natLt boolOr isSomeE samplePrim sampleChal queryPrim liftPrimComp
  sessionIdTy sessionIdToVal drKeyTy msgKeysTy authRespTy sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone firstMsgADE sidEq saltBytesE sameSaltKeyE
  hkdfRoC rootRoC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy muPend muBad emptyMuE muStToVal
  bytesTake etmBodyE etmBody24E etmTagE macInputE natLe queryHmacEval
  pendHitE dedupE mapMV hmEncPreC encPostC hmForgeC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
  authRespAtomicTy liftExpr2 dispatchAuthQ aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 bKeyTy mkKeyTy mkKeyToVal mkKeyEq
  m5Irc m5Mkc emptyAuthM5StateE dummyMsgKeysE iasAd iasAeadCt iasMsgPlainWire
  authM5AtomicTy authM5ShadowStTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsDrKey pmsCk1_0
  pmsSpqrCoins pmsMsgPlain m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC
  m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched?
  pmrSameEph pmrHstDec pmrTag prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC evalCorruptedTailKC)

/-! ## Section 1: Clamped Arm Counts and State Types -/

/-- Clamped Branch-A arm count (`min b.q_total S.N_sess_tot`). -/
@[expose] def intArmMA (S : Setup) (b : QueryBudget) : ℕ := min b.q_total S.N_sess_tot

/-- Clamped SendTag arm count (`min b.q_total S.N_send_tot`). -/
@[expose] def intArmMS (S : Setup) (b : QueryBudget) : ℕ := min b.q_total S.N_send_tot

/-- Clamped Branch-B arm count (`min b.q_total S.N_recv_tot`). -/
@[expose] def intArmMB (S : Setup) (b : QueryBudget) : ℕ := min b.q_total S.N_recv_tot

abbrev sendKeysTy : PT := .list (.prod sessionIdTy .nat)
abbrev saltKeysTy : PT := .list (.prod (.prod sessionIdTy (B 32)) .nat)

/-- Branch-A extra state `(jt, (sendKeys, (saltKeys, (nextKey, muSt))))`. -/
abbrev armAStTy : PT := .prod .nat (.prod sendKeysTy (.prod saltKeysTy (.prod .nat muStTy)))

/-- SendTag extra state `(sIdx, (sendCount, (nonB2RootKeys, forgedBNoHit)))`. -/
abbrev armSStTy : PT := .prod .nat (.prod .nat (.prod (.list (B 32)) .bool))

/-- Branch-B extra state `(j_mk, (nonB2RootKeys, (bornMkKeys, (targetMkKey?, forgedMk))))`. -/
abbrev armBStTy : PT :=
  .prod .nat (.prod (.list (B 32)) (.prod (.list mkKeyTy) (.prod (.opt mkKeyTy) .bool)))

/-- Three-way tagged arm-specific state. -/
abbrev intArmStateTy : PT := .sum armAStTy (.sum armSStTy armBStTy)

abbrev intArmAtomicTy : Ty pqAtomicSig := embedTy intArmStateTy

/-- Full atomic state of `prfHmacM5_1KeyKindProg`: `((mst, roBothAvl), armSt)`. -/
abbrev intShadowStTy : Ty pqAtomicSig := .prod authM5ShadowStTy intArmAtomicTy

abbrev RSIntArm : PT := .prod RSM5 intArmStateTy

/-! ### Value Encoders -/

@[expose, simp] def sendKeysToVal {S : Setup} (l : List (SessionId S × ℕ)) : sendKeysTy.denote :=
  l.map (fun (sid, idx) => (sessionIdToVal sid, idx))

@[expose, simp] def saltKeysToVal {S : Setup}
    (l : List ((SessionId S × List.Vector UInt8 32) × ℕ)) : saltKeysTy.denote :=
  l.map (fun ((sid, salt), idx) => ((sessionIdToVal sid, salt.toList), idx))

@[expose, simp] def armAStToVal {S : Setup} (jt : ℕ) (aSt : AuthM5MuAState S)
    (prfSt : PrfHmacMuState) : armAStTy.denote :=
  (jt, (sendKeysToVal aSt.sendKeys, (saltKeysToVal aSt.saltKeys, (aSt.nextKey, muStToVal prfSt))))

@[expose, simp] def armSStToVal {S : Setup} (sIdx : ℕ) (bSt : AuthM5MonBState S) :
    armSStTy.denote :=
  (sIdx, (bSt.sendCount, (bSt.nonB2RootKeys, bSt.forgedBNoHit)))

@[expose, simp] def armBStToVal {S : Setup} (j_mk : ℕ) (bSt : AuthM5PrfBState S) :
    armBStTy.denote :=
  (j_mk, (bSt.nonB2RootKeys,
    (bSt.bornMkKeys.map mkKeyToVal, (bSt.targetMkKey?.map mkKeyToVal, bSt.forgedMk))))

/-! ### Projections, Constructors, and Pure State Helpers -/

section Accessors

variable {Γ : List PT}

@[expose, reducible] def armAJt (a : Expr pqxdhOps Γ armAStTy) : Expr pqxdhOps Γ .nat := .fst a
@[expose, reducible] def armASendKeys (a : Expr pqxdhOps Γ armAStTy) : Expr pqxdhOps Γ sendKeysTy :=
  .fst (.snd a)
@[expose, reducible] def armASaltKeys (a : Expr pqxdhOps Γ armAStTy) : Expr pqxdhOps Γ saltKeysTy :=
  .fst (.snd (.snd a))
@[expose, reducible] def armANextKey (a : Expr pqxdhOps Γ armAStTy) : Expr pqxdhOps Γ .nat :=
  .fst (.snd (.snd (.snd a)))
@[expose, reducible] def armAMuSt (a : Expr pqxdhOps Γ armAStTy) : Expr pqxdhOps Γ muStTy :=
  .snd (.snd (.snd (.snd a)))
@[expose, reducible] def armAMk (jt : Expr pqxdhOps Γ .nat) (sk : Expr pqxdhOps Γ sendKeysTy)
    (sa : Expr pqxdhOps Γ saltKeysTy) (nk : Expr pqxdhOps Γ .nat) (mu : Expr pqxdhOps Γ muStTy) :
    Expr pqxdhOps Γ armAStTy :=
  .pair jt (.pair sk (.pair sa (.pair nk mu)))

@[expose, reducible] def armSSIdx (s : Expr pqxdhOps Γ armSStTy) : Expr pqxdhOps Γ .nat := .fst s
@[expose, reducible] def armSSendCount (s : Expr pqxdhOps Γ armSStTy) : Expr pqxdhOps Γ .nat :=
  .fst (.snd s)
@[expose, reducible] def armSNonB2 (s : Expr pqxdhOps Γ armSStTy) :
    Expr pqxdhOps Γ (.list (B 32)) := .fst (.snd (.snd s))
@[expose, reducible] def armSForged (s : Expr pqxdhOps Γ armSStTy) : Expr pqxdhOps Γ .bool :=
  .snd (.snd (.snd s))
@[expose, reducible] def armSMk (sIdx sc : Expr pqxdhOps Γ .nat)
    (nb : Expr pqxdhOps Γ (.list (B 32))) (fg : Expr pqxdhOps Γ .bool) :
    Expr pqxdhOps Γ armSStTy :=
  .pair sIdx (.pair sc (.pair nb fg))

@[expose, reducible] def armBJmk (b : Expr pqxdhOps Γ armBStTy) : Expr pqxdhOps Γ .nat := .fst b
@[expose, reducible] def armBNonB2 (b : Expr pqxdhOps Γ armBStTy) :
    Expr pqxdhOps Γ (.list (B 32)) := .fst (.snd b)
@[expose, reducible] def armBBornMk (b : Expr pqxdhOps Γ armBStTy) :
    Expr pqxdhOps Γ (.list mkKeyTy) := .fst (.snd (.snd b))
@[expose, reducible] def armBTargetMk? (b : Expr pqxdhOps Γ armBStTy) :
    Expr pqxdhOps Γ (.opt mkKeyTy) := .fst (.snd (.snd (.snd b)))
@[expose, reducible] def armBForged (b : Expr pqxdhOps Γ armBStTy) : Expr pqxdhOps Γ .bool :=
  .snd (.snd (.snd (.snd b)))
@[expose, reducible] def armBMk (jmk : Expr pqxdhOps Γ .nat)
    (nb : Expr pqxdhOps Γ (.list (B 32))) (born : Expr pqxdhOps Γ (.list mkKeyTy))
    (tk? : Expr pqxdhOps Γ (.opt mkKeyTy)) (fg : Expr pqxdhOps Γ .bool) :
    Expr pqxdhOps Γ armBStTy :=
  .pair jmk (.pair nb (.pair born (.pair tk? fg)))

/-- Increments `sendCount` on the SendTag arm; leaves Branch A and Branch B unchanged. -/
@[expose] def bumpSendCountIfSE (arm : Expr pqxdhOps Γ intArmStateTy) :
    Expr pqxdhOps Γ intArmStateTy :=
  eCaseSum arm
    (fun a => .inl (v a))
    (fun sb => eCaseSum (v sb)
      (fun s => .inr (.inl (armSMk (armSSIdx (v s)) (.add (armSSendCount (v s)) (.nat 1))
        (armSNonB2 (v s)) (armSForged (v s)))))
      (fun b => .inr (.inr (v b))))

/-- Conses `rk` onto `nonB2RootKeys` on SendTag and Branch B; leaves Branch A unchanged. -/
@[expose] def addNonB2IfSBE (arm : Expr pqxdhOps Γ intArmStateTy) (rk : Expr pqxdhOps Γ (B 32)) :
    Expr pqxdhOps Γ intArmStateTy :=
  eLet (.pair arm rk) fun p =>
  eCaseSum (.fst (v p))
    (fun a => .inl (v a))
    (fun sb => eCaseSum (v sb)
      (fun s => .inr (.inl (armSMk (armSSIdx (v s)) (armSSendCount (v s))
        (.cons (.snd (v p)) (armSNonB2 (v s))) (armSForged (v s)))))
      (fun b => .inr (.inr (armBMk (armBJmk (v b)) (.cons (.snd (v p)) (armBNonB2 (v b)))
        (armBBornMk (v b)) (armBTargetMk? (v b)) (armBForged (v b))))))

end Accessors

/-- Atomic O(1) lift of `addNonB2IfSBE` for the `.roRootQuery` arm. -/
@[expose] def addNonB2IfSBAtomicE {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    Expr pqAtomicOps Γ intArmAtomicTy :=
  liftExpr2
    (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero)))
    armE rkE

/-! ## Section 2: Branch-A Send Tail, Recv Schedule, and Finish (`pqxdhOps`) -/

section BranchA

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

/-- Branch-A post-prepare send tail matching `stepAuthM5MuAPrim` fused with `prfHmacMuStep`. -/
@[expose] def m5IntASendTailC (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (aSt : Var Γ₃ armAStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ (.prod RSM5 armAStTy) :=
  .ite (pmsIsIdeal (v p))
    (bindV (sampleChal .bytes32) fun mkSeed =>
     bindV (sampleChal .bytes32) fun ck1_1 =>
     bindV (liftPrimComp (queryPrim (.spqrInitSend 32 authMaxWireLen)
       (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))))) fun sp? =>
     caseOptV (v sp?)
       (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v aSt))) fun sp =>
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
       (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p)))
         (armAMk (armAJt (v aSt)) (armASendKeys (v aSt)) (armASaltKeys (v aSt))
           (armANextKey (v aSt)) (.snd (v ctSt)))))
       fun aeadCt =>
         letV (finishAuthM5SendNoPE (v p) (v mkSeed) (v ck1_1) (.fst (.snd (v sp)))
           (.snd (.snd (v sp))) dummyMsgKeysE (v ad) (v aeadCt) (pmsMsgPlain (v p)) (v mst)) fun r =>
         .ret (.pair (v r)
           (armAMk (armAJt (v aSt)) (.cons (.pair (pmsSid (v p)) (v idx)) (armASendKeys (v aSt)))
             (armASaltKeys (v aSt)) (.add (v idx) (.nat 1)) (.snd (v ctSt)))))
    (bindV (liftPrimComp (finishNonIdealSendKC p mst)) fun r =>
     .ret (.pair (v r) (v aSt)))

/-- Branch-A receive schedule matching `evalAuthM5MonARecvScheduleMuPrim` fused with `hmForgeP`
    (purely over `pqPrimIface`; `hmForgeC` is factored once). -/
@[expose] def m5IntARecvSchedC (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod m5RecvSchedResTy armAStTy) :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     bindV (rootRoC K_ro st (.fst (.fst (v rDr))) (pmrDhR (v p))) fun rRk =>
     .ite (pmrIsUncorr (v p))
       (.ret (.pair (.pair .none (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
         (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v aSt)))
       (bindV (evalCorruptedTailKC (.fst (v rDr)) (.fst (.fst (v rRk))) (.snd (.fst (v rRk)))
           (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))) fun opt =>
        .ret (.pair (.pair (v opt) (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
          (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v aSt))))
    fun s =>
      .ite (pmrSameEph (v p))
        (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
            (.pair (.snd (.snd (iasDrKey (v s)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
             (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v aSt)))
           fun sp =>
             .ite (.and (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                 (.and (bytesBeq 8318 (pmrAd (v p)) (iasAd (v s)))
                   (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (v s)))))
               (.ret (.pair (.pair (.some (.pair (iasDrKey (v s)) (.pair (iasRk1 (v s))
                 (.pair (iasCk1_1 (v s)) (iasMsgPlainWire (v s))))))
                 (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v aSt)))
               (letV ((.ite (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                   (eCaseOpt (eFind K_on (armASendKeys (v aSt)) fun e => sidEq (.fst (v e)) (iasSid (v s)))
                     .none
                     fun hit => .some (.pair (.snd (v hit))
                       (.pair (armASaltKeys (v aSt)) (armANextKey (v aSt)))))
                   (eLet (saltBytesE (.snd (v sp))) fun effSalt =>
                    eCaseOpt (eFind K_on (armASaltKeys (v aSt)) fun e =>
                        .and (sidEq (.fst (.fst (v e))) (iasSid (v s)))
                          (bytesBeq 32 (.snd (.fst (v e))) (v effSalt)))
                      (.some (.pair (armANextKey (v aSt))
                        (.pair (.cons (.pair (.pair (iasSid (v s)) (v effSalt)) (armANextKey (v aSt)))
                          (armASaltKeys (v aSt))) (.add (armANextKey (v aSt)) (.nat 1)))))
                      fun hit => .some (.pair (.snd (v hit))
                        (.pair (armASaltKeys (v aSt)) (armANextKey (v aSt)))))) :
                   Expr pqxdhOps _ (.opt (.prod .nat (.prod saltKeysTy .nat)))) fun forgeArg? =>
                caseOptV (v forgeArg?)
                  (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                    (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v aSt)))
                  fun fa =>
                    bindV (hmForgeC K_on (.pair (armAJt (v aSt)) (.pair (.fst (v fa))
                      (.pair (pmrAd (v p)) (.pair (pkmAeadCt (pmrMsg (v p))) (armAMuSt (v aSt)))))))
                      fun mu' =>
                    .ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                      (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                      (armAMk (armAJt (v aSt)) (armASendKeys (v aSt))
                        (.fst (.snd (v fa))) (.snd (.snd (v fa))) (v mu')))))
        (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
         .ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
           (.pair (.snd (v rIrc)) (m5Mkc (v mst)))))) (v aSt)))

/-- Branch-A finalizer matching `prfHmacFinish` on `armAStTy`. -/
@[expose] def m5IntAFinishC (K_on : ℕ) (aSt : Expr pqxdhOps Δ armAStTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ .bool :=
  letV aSt fun a =>
  letV (armAJt (v a)) fun jt =>
  letV (armAMuSt (v a)) fun mst =>
  letV (muPend (v mst)) fun pend =>
  letV (eMap K_on (v pend) fun e => .pair (.fst (v e)) (.fst (.snd (v e)))) fun pts0 =>
  letV (dedupE K_on pts0) fun pts =>
  bindV (mapMV K_on (v pts) fun pt =>
      bindV (.ite (natLt (.fst (v pt)) (v jt)) (sampleChal .bytes32)
        (queryHmacEval (.snd (v pt)))) fun t =>
      letV (.pair (v pend) (.pair (.fst (v pt)) (.pair (.snd (v pt)) (v t)))) fun ha =>
      .ret (pendHitE K_on ha)) fun hits =>
  .ret (boolOr (muBad (v mst)) (eAny K_on (v hits) fun h => v h))

end BranchA

/-! ## Section 3: SendTag Arm Send Tail and Recv Schedule (`pqxdhOps`) -/

section BranchS

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

/-- SendTag post-prepare send tail matching `finishSendTagChal`. -/
@[expose] def m5IntSSendTailC (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (sSt : Var Γ₃ armSStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ (.prod RSM5 armSStTy) :=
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
    (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p)))
      (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))))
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
     .ret (.pair (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v aeadCt)
       (pmsMsgPlain (v p)) (v mst))
       (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))))
    (bindV (liftPrimComp (queryPrim (.deriveMsgKeys 32)
       (.pair (.fst (v ckP)) (.fst (.snd (v sp)))))) fun mk =>
     bindV (liftPrimComp (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p)))))) fun ct =>
     .ret (.pair (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v ct)
       (pmsMsgPlain (v p)) (v mst))
       (armSMk (armSSIdx (v sSt)) (v sc') (v nonB2') (armSForged (v sSt)))))

/-- 4-query `aeadDec.isSome` check helper for SendTag (`evalAuthM5MonBRecvSchedulePrim`). -/
@[expose] def m5IntSCheckDecC (pqrKey ck0 : Expr pqxdhOps Δ (B 32))
    (ad : Expr pqxdhOps Δ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  letV (.pair pqrKey (.pair ck0 (.pair ad (.pair pqMsg aeadCt)))) fun args =>
  letV (.fst (v args)) fun pkV =>
  letV (.fst (.snd (v args))) fun ckV =>
  letV (.fst (.snd (.snd (v args)))) fun adV =>
  letV (.fst (.snd (.snd (.snd (v args))))) fun pqV =>
  letV (.snd (.snd (.snd (.snd (v args))))) fun ctV =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen) (.pair (v pkV) (v pqV))) fun sp? =>
  caseOptV (v sp?) (.ret (.bool false)) fun sp =>
  bindV (queryPrim .chainKdfSeed (v ckV)) fun ms =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v ms) (.snd (v sp)))) fun mk =>
  bindV (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
    (.pair (v mk) (.pair (v adV) (v ctV)))) fun dec? =>
  .ret (isSomeE (v dec?))

/-- SendTag receive schedule matching `evalAuthM5MonBRecvSchedulePrim` (purely over `pqPrimIface`;
    `nonB2RootKeys.contains` uses fuel `K_ro`). -/
@[expose] def m5IntSRecvSchedC (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod m5RecvSchedResTy armSStTy) :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     bindV (rootRoC K_ro st (.fst (.fst (v rDr))) (pmrDhR (v p))) fun rRk =>
     .ite (pmrIsUncorr (v p))
       (bindV (.ite (eAny K_ro (armSNonB2 (v sSt)) fun k => bytesBeq 32 (v k) (.fst (.fst (v rDr))))
           (.ret (.bool false))
           (m5IntSCheckDecC (.snd (.snd (.fst (v rDr)))) (.snd (.fst (v rRk)))
             (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p))))) fun fB =>
        .ret (.pair (.pair .none (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
          (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
          (armSMk (armSSIdx (v sSt)) (armSSendCount (v sSt)) (armSNonB2 (v sSt))
            (boolOr (armSForged (v sSt)) (v fB)))))
       (bindV (evalCorruptedTailKC (.fst (v rDr)) (.fst (.fst (v rRk))) (.snd (.fst (v rRk)))
           (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))) fun opt =>
        .ret (.pair (.pair (v opt) (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
          (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
          (armSMk (armSSIdx (v sSt)) (armSSendCount (v sSt))
            (.cons (.fst (.fst (v rDr))) (armSNonB2 (v sSt))) (armSForged (v sSt))))))
    fun s =>
      .ite (pmrSameEph (v p))
        (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
            (.pair (.snd (.snd (iasDrKey (v s)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
             (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v sSt)))
           fun sp =>
             .ite (.and (.and (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                 (bytesBeq 8318 (pmrAd (v p)) (iasAd (v s))))
                 (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (v s))))
               (.ret (.pair (.pair (.some (.pair (iasDrKey (v s)) (.pair (iasRk1 (v s))
                 (.pair (iasCk1_1 (v s)) (iasMsgPlainWire (v s))))))
                 (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v sSt)))
               (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                 (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (v sSt))))
        (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
         bindV (m5IntSCheckDecC (.snd (.snd (iasDrKey (v s)))) (.snd (.fst (v rIrc)))
           (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))) fun fB =>
         .ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
           (.pair (.snd (v rIrc)) (m5Mkc (v mst))))))
           (armSMk (armSSIdx (v sSt)) (armSSendCount (v sSt)) (armSNonB2 (v sSt))
             (boolOr (armSForged (v sSt)) (v fB)))))

end BranchS

/-! ## Section 4: Branch-B Send Tail and Recv Schedule (`pqxdhOps`) -/

section BranchB

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

/-- Branch-B post-prepare send tail calling `finishUnifSendKC` directly. -/
@[expose] def m5IntBSendTailC (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (bSt : Var Γ₃ armBStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSM5 armBStTy) :=
  letV (armBNonB2 (v bSt)) fun nb =>
  bindV (finishUnifSendKC p mst nb) fun r =>
  .ret (.pair (.fst (v r))
    (armBMk (armBJmk (v bSt)) (.snd (v r)) (armBBornMk (v bSt))
      (armBTargetMk? (v bSt)) (armBForged (v bSt))))

/-- Factored `evalMkBirthTagChal` in `pqPrfHmacIface` (`queryHmacEval` appears once). -/
@[expose] def m5IntBTagChalC (K_on : ℕ) (bSt : Var Γ₁ armBStTy)
    (mkKey : Expr pqxdhOps Δ mkKeyTy)
    (ad : Expr pqxdhOps Δ (B 8318))
    (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ armBStTy :=
  letV (.pair mkKey (.pair ad aeadCt)) fun args =>
  letV (.fst (v args)) fun mkK =>
  letV (.fst (.snd (v args))) fun adV =>
  letV (.snd (.snd (v args))) fun ctV =>
  letV (armBBornMk (v bSt)) fun born =>
  letV (armBTargetMk? (v bSt)) fun tk? =>
  letV (.ite (eAny K_on (v born) fun e => mkKeyEq (v e) (v mkK))
      (.pair (eCaseOpt (v tk?) (.bool false) fun tk => mkKeyEq (v tk) (v mkK))
        (.pair (v born) (v tk?)))
      (.ite (natEq (.len (v born)) (armBJmk (v bSt)))
        (.pair (.bool true) (.pair (.cons (v mkK) (v born)) (.some (v mkK))))
        (.pair (.bool false) (.pair (.cons (v mkK) (v born)) (v tk?))))) fun upd =>
  .ite (.and (.fst (v upd)) (natLe (.nat 24) (bytesLen authMaxWireLen (v ctV))))
    (bindV (queryHmacEval (macInputE (v adV) (etmBodyE (v ctV)))) fun tag =>
     .ret (armBMk (armBJmk (v bSt)) (armBNonB2 (v bSt))
       (.fst (.snd (v upd))) (.snd (.snd (v upd)))
       (boolOr (armBForged (v bSt))
         (bytesBeq 32 (etmTagE (v ctV)) (bytesTake 32 (.nat 8) (v tag))))))
    (.ret (armBMk (armBJmk (v bSt)) (armBNonB2 (v bSt))
      (.fst (.snd (v upd))) (.snd (.snd (v upd))) (armBForged (v bSt))))

/-- Pre-challenge Branch-B receive schedule (`pqPrimIface`), returning `(schedRes, (nonB2', mkKey?))`
    so `m5IntBTagChalC` is factored once outside the branches. -/
@[expose] def m5IntBRecvPreC (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod m5RecvSchedResTy (.prod (.list (B 32)) (.opt mkKeyTy))) :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     bindV (rootRoC K_ro st (.fst (.fst (v rDr))) (pmrDhR (v p))) fun rRk =>
     .ite (pmrIsUncorr (v p))
       (.ite (eAny K_ro (armBNonB2 (v bSt)) fun k => bytesBeq 32 (v k) (.fst (.fst (v rDr))))
         (.ret (.pair (.pair .none (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
           (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none)))
         (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
             (.pair (.snd (.snd (.fst (v rDr)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
          caseOptV (v sp?)
            (.ret (.pair (.pair .none (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
              (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none)))
            fun sp =>
              .ret (.pair (.pair .none (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
                (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                (.pair (armBNonB2 (v bSt))
                  (.some (.pair (.inr (.pair (.fst (.fst (v rDr))) (pmrDhR (v p))))
                    (saltBytesE (.snd (v sp)))))))))
       (bindV (evalCorruptedTailKC (.fst (v rDr)) (.fst (.fst (v rRk))) (.snd (.fst (v rRk)))
           (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))) fun opt =>
        .ret (.pair (.pair (v opt) (.pair (.snd (v rDr)) (.pair (.snd (v rRk))
          (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
          (.pair (.cons (.fst (.fst (v rDr))) (armBNonB2 (v bSt))) .none))))
    fun s =>
      .ite (pmrSameEph (v p))
        (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
            (.pair (.snd (.snd (iasDrKey (v s)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
             (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none)))
           fun sp =>
             .ite (.and (.and (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                 (bytesBeq 8318 (pmrAd (v p)) (iasAd (v s))))
                 (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (v s))))
               (.ret (.pair (.pair (.some (.pair (iasDrKey (v s)) (.pair (iasRk1 (v s))
                 (.pair (iasCk1_1 (v s)) (iasMsgPlainWire (v s))))))
                 (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none)))
               (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                 (.pair (m5Irc (v mst)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none))))
        (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
         bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
             (.pair (.snd (.snd (iasDrKey (v s)))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
             (.pair (.snd (v rIrc)) (m5Mkc (v mst)))))) (.pair (armBNonB2 (v bSt)) .none)))
           fun sp =>
             .ret (.pair (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
               (.pair (.snd (v rIrc)) (m5Mkc (v mst))))))
               (.pair (armBNonB2 (v bSt))
                 (.some (.pair (.inl (.pair (iasSid (v s)) (pmrDhR (v p))))
                   (saltBytesE (.snd (v sp))))))))

/-- Full Branch-B receive schedule matching `evalAuthM5PrfBRecvSchedulePrim`. -/
@[expose] def m5IntBRecvSchedC (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Δ (.prod m5RecvSchedResTy armBStTy) :=
  bindV (liftPrimComp (m5IntBRecvPreC K_on K_ro mst p bSt)) fun pre =>
  caseOptV (.snd (.snd (v pre)))
    (.ret (.pair (.fst (v pre))
      (armBMk (armBJmk (v bSt)) (.fst (.snd (v pre))) (armBBornMk (v bSt))
        (armBTargetMk? (v bSt)) (armBForged (v bSt)))))
    fun mkK =>
      bindV (m5IntBTagChalC K_on bSt (v mkK) (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p)))) fun bSt' =>
      .ret (.pair (.fst (v pre)) (v bSt'))

end BranchB

/-! ## Section 5: Factored Send, Recv, Init, and Finish (`pqxdhOps`) -/

section UnifiedLeg

/-- Unified 3-arm send handler (`prepareAuthM5SendKC` factored once per `opk`). -/
@[expose] def m5IntSendKC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod authM5StateTy intArmStateTy) sendQTy] RSIntArm :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun arm =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair aNone (v mst)) (bumpSendCountIfSE (v arm)))) <|
  bindV (liftPrimComp (prepareAuthM5SendKC false S F.K_on F.K_ro opk (.bool false) mst x)) fun p? =>
  caseOptV (v p?)
    (.ret (.pair (.pair aNone (v mst)) (bumpSendCountIfSE (v arm)))) fun p =>
  caseSumV (v arm)
    (fun aSt =>
      bindV (m5IntASendTailC F.K_on p mst aSt) fun r =>
      .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
    (fun sb => caseSumV (v sb)
      (fun sSt =>
        bindV (m5IntSSendTailC p mst sSt) fun r =>
        .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
      (fun bSt =>
        bindV (liftPrimComp (m5IntBSendTailC p mst bSt)) fun r =>
        .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))

/-- Unified 3-arm recv handler (`prepareAuthM5RecvKC` and `finishAuthM5RecvKC` factored once). -/
@[expose] def m5IntRecvKC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod authM5StateTy intArmStateTy) recvQTy] RSIntArm :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun arm =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  bindV (liftPrimComp (prepareAuthM5RecvKC false S F.K_on opk mst x)) fun p? =>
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

/-- Clamped 3-arm init in `pqxdhOps`: draws one slot index from `M_A + M_S + M_B` and `secb`. -/
@[expose] def m5IntInitLegC (S : Setup) (b : QueryBudget) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.unit] (.prod .unit (.prod authM5StateTy intArmStateTy)) :=
  let mA := intArmMA S b
  let mS := intArmMS S b
  let mB := intArmMB S b
  bindV (sampleChal (.index (mA + mS + mB))) fun idx =>
  bindV (sampleChal .bool) fun secb =>
  letV (.ite (natLt (v idx) (.nat mA))
      (.inl (armAMk (v idx) .nil .nil (.nat 0) emptyMuE))
      (.ite (natLt (v idx) (.nat (mA + mS)))
        (.inr (.inl (armSMk (.sub (v idx) (.nat mA)) (.nat 0) .nil (.bool false))))
        (.inr (.inr (armBMk (.sub (.sub (v idx) (.nat mA)) (.nat mS))
          .nil .nil .none (.bool false)))))) fun armSt =>
  .ret (.pair .unit (.pair (emptyAuthM5StateE (v secb)) (v armSt)))

/-- Unified 3-arm finish in `pqxdhOps`. -/
@[expose] def m5IntFinishLegC (K_on : ℕ) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [intArmStateTy] .bool :=
  caseSumV (.var .zero)
    (fun a => m5IntAFinishC K_on (v a))
    (fun sb => caseSumV (v sb)
      (fun s => .ret (armSForged (v s)))
      (fun b => .ret (armBForged (v b))))

end UnifiedLeg

/-! ## Section 6: Atomic Kind-Split `prfHmacM5_1KeyKindProg` -/

/-- Atomic init lifting `m5IntInitLegC` and attaching the empty AVL RO shadow tables. -/
@[expose] def prfHmacM5InitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit intShadowStTy) :=
  .bind (mapComp tlPrfHmac (m5IntInitLegC S b))
    (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0)))))

/-- Shared atomic base-query arm (`initPrin`, `corruptIK`, `genSPK`, `genOPK`, `registerKey`):
    operates only on `mst` and preserves both `roBothAvl` and `armSt` unchanged. -/
@[expose] def m5IntBaseArmC (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqPrfHmacIface (embedTy arg :: intShadowStTy :: Γ)
      (.prod (authCodec S).R intShadowStTy) :=
  .bind (liftM5PrimChal1 tlPrfHmac
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (.fst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))

/-- Atomic send arm lifting `m5IntSendKC` and syncing the AVL RO shadow tables once. -/
@[expose] def m5IntSendArmC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStTy) :=
  .bind (liftM5Comp1 tlPrfHmac (m5IntSendKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

/-- Atomic recv arm lifting `m5IntRecvKC` and syncing the AVL RO shadow tables once. -/
@[expose] def m5IntRecvArmC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStTy) :=
  .bind (liftM5Comp1 tlPrfHmac (m5IntRecvKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))

/-- Atomic 12-way query handler for `prfHmacM5_1KeyKindProg`. -/
@[expose] def prfHmacM5HandleC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [intShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStTy) :=
  dispatchAuthQ (.var (.succ .zero))
    (m5IntBaseArmC S (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
    (m5IntBaseArmC S (fun mst u => m5CorruptB false F.K_on mst u))
    (m5IntBaseArmC S (fun mst x => m5GenSpkB false F.K_on mst x))
    (m5IntBaseArmC S (fun mst x => m5GenOpkB false F.K_on mst x))
    (m5IntSendArmC S F true)
    (m5IntSendArmC S F false)
    (m5IntRecvArmC S F true)
    (m5IntRecvArmC S F false)
    (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
    (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))
    (.ret (.pair aNoneAtomicE .v1))
    (m5IntBaseArmC S (fun mst sk => m5RegisterB false mst sk))

/-- Atomic finish lifting `m5IntFinishLegC`. -/
@[expose] def prfHmacM5FinishC (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [intShadowStTy, .bool] .bool :=
  liftM5Comp1 tlPrfHmac (m5IntFinishLegC F.K_on) (.snd .v0)

/-- Kind-split Audit M5 3-arm `PrfHmac` `CostedReduction` over `pqAtomicOps` and `pqPrfHmacIface`. -/
@[expose] def prfHmacM5_1KeyKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ      := intShadowStTy
    init   := prfHmacM5InitC S b
    handle := prfHmacM5HandleC S F
    finish := prfHmacM5FinishC F }

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt
