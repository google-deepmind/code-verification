/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import

/-!
# Kind-Split `ReductionDsl` Programs for Audit M5 Recv-Side Slot PRFs (`ckRecv` & `mkRecv`)

Defines the shadow-indexed per-query-kind `pqAtomicOps` reductions matching the two recv-side
slot-PRF reductions in `Auth1KeyM5SlotPrf.lean`:
- `prfCkRecv1KeyKindProg S b` (`pqAuthPrimIface`, matching `prfCkRecvReductionAuth1Key`),
- `prfMkRecv1KeyKindProg S b` (`pqPrfMkIface`, matching `prfMkRecvReductionAuth1Key`),

with the target slot `cSlot` clamped to `min b.q_total S.N_recv_tot` (no large-literal
`.litNat S.N_*` constants in `ReductionDsl` syntax) and shared `O(log cap)` AVL-shadowed
`roQuery` / `roRootQuery` arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle
  msgKeyPrfOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy embedVal mapExpr mapComp compRename
  tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV caseSumV eLet eCaseOpt eAny
  litB bytesBeq bytesBeqWM natEq isSomeE sameSaltKeyE
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp
  drKeyTy msgKeysTy authRespTy sendQTy recvQTy
  pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone hkdfRoC rootRoC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE liftExpr2
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 bKeyTy bKeyToVal bKeyEq isTargetB2RootKeyE
  emptyAuthM5StateE iasAd iasAeadCt iasMsgPlainWire
  authM5AtomicTy authM5ShadowStTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  prepareAuthM5SendKC pmsIsIdeal pmsDrKey finishUnifSendKC
  preparedM5RecvTy m5RecvSchedResTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr
  pmrMatched? pmrSameEph pmrHstDec pmrTag m5Irc m5Mkc
  prepareAuthM5RecvKC finishAuthM5RecvKC evalIdealRootCacheKC)
open _root_.Proofs.SignalPqxdh.Security (AuthM5SlotState)

/-! ## Section 1: Slot Metadata Types, Value Encoders, and Accessors -/

/-- Slot-tracking metadata paired with `authM5StateTy`:
    `(halted, (forgedSlot, (targetKey?, (nonB2RootKeys, (cSlot, (mkSeedChal, (bornKeys, bornCount)))))))`. -/
abbrev m5SlotMetaTy : PT :=
  .prod .bool
    (.prod .bool
      (.prod (.opt bKeyTy)
        (.prod (.list (B 32))
          (.prod .nat
            (.prod (B 32)
              (.prod (.list bKeyTy) .nat))))))

/-- Return type of `pqxdhOps` send/recv handlers: `((resp, mst'), meta')`. -/
abbrev m5SlotResLegTy : PT := .prod RSM5 m5SlotMetaTy

/-- Return type of the shared `pqPrimIface` recv schedule pre-step:
    `Option (schedRes × (meta' × Option drKey))`. -/
abbrev m5SlotRecvPreTy : PT :=
  .opt (.prod m5RecvSchedResTy (.prod m5SlotMetaTy (.opt drKeyTy)))

/-- Atomic embedded slot metadata type. -/
@[reducible, expose] def m5SlotMetaAtomTy : Ty pqAtomicSig := embedTy m5SlotMetaTy

/-- Full shadow-indexed state for `prfCkRecv1KeyKindProg` and `prfMkRecv1KeyKindProg`:
    `((mst, roBothAvl), meta)`. -/
@[reducible, expose] def m5SlotShadowStTy : Ty pqAtomicSig :=
  .prod authM5ShadowStTy m5SlotMetaAtomTy

/-- Encodes `(cSlot, mkSeedChal, sSt)` into `m5SlotMetaTy.denote`. -/
@[expose, simp] def m5SlotMetaToVal {S : Setup} (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) : m5SlotMetaTy.denote :=
  (sSt.halted,
    (sSt.forgedSlot,
      (sSt.targetKey?.map bKeyToVal,
        (sSt.nonB2RootKeys,
          (cSlot,
            (mkSeedChal,
              (sSt.bornKeys.map bKeyToVal, sSt.bornKeys.length)))))))

/-! ### `pqxdhOps` metadata accessors and updaters -/

@[expose, reducible] def smHalted {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ .bool := .fst m
@[expose, reducible] def smForged {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ .bool := .fst (.snd m)
@[expose, reducible] def smTargetKey? {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ (.opt bKeyTy) := .fst (.snd (.snd m))
@[expose, reducible] def smNonB2 {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ (.list (B 32)) := .fst (.snd (.snd (.snd m)))
@[expose, reducible] def smCSlot {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ .nat := .fst (.snd (.snd (.snd (.snd m))))
@[expose, reducible] def smMkSeed {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd m)))))
@[expose, reducible] def smBornKeys {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ (.list bKeyTy) := .fst (.snd (.snd (.snd (.snd (.snd (.snd m))))))
@[expose, reducible] def smBornCount {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy) :
    Expr pqxdhOps Γ .nat := .snd (.snd (.snd (.snd (.snd (.snd (.snd m))))))

@[expose, reducible] def smUpd {Γ : List PT} (m : Expr pqxdhOps Γ m5SlotMetaTy)
    (halted : Expr pqxdhOps Γ .bool := smHalted m)
    (forged : Expr pqxdhOps Γ .bool := smForged m)
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy) := smTargetKey? m)
    (nonB2 : Expr pqxdhOps Γ (.list (B 32)) := smNonB2 m)
    (cSlot : Expr pqxdhOps Γ .nat := smCSlot m)
    (mkSeed : Expr pqxdhOps Γ (B 32) := smMkSeed m)
    (born : Expr pqxdhOps Γ (.list bKeyTy) := smBornKeys m)
    (bornCnt : Expr pqxdhOps Γ .nat := smBornCount m) :
    Expr pqxdhOps Γ m5SlotMetaTy :=
  .pair halted (.pair forged (.pair tk? (.pair nonB2 (.pair cSlot (.pair mkSeed (.pair born bornCnt))))))

@[expose] def emptyM5SlotMetaE {Γ : List PT}
    (cSlot : Expr pqxdhOps Γ .nat) (mkSeed : Expr pqxdhOps Γ (B 32)) :
    Expr pqxdhOps Γ m5SlotMetaTy :=
  .pair (.bool false)
    (.pair (.bool false)
      (.pair .none
        (.pair .nil
          (.pair cSlot
            (.pair mkSeed
              (.pair .nil (.nat 0)))))))

/-! ### `pqAtomicOps` metadata accessors and updaters -/

@[expose, reducible] def slotHaltedAtomE {Γ : List (Ty pqAtomicSig)}
    (s : Expr pqAtomicOps Γ m5SlotShadowStTy) : Expr pqAtomicOps Γ .bool :=
  .fst (.snd s)

@[expose, reducible] def slotForgedAtomE {Γ : List (Ty pqAtomicSig)}
    (s : Expr pqAtomicOps Γ m5SlotShadowStTy) : Expr pqAtomicOps Γ .bool :=
  .fst (.snd (.snd s))

@[expose, reducible] def slotTargetKeyAtomE {Γ : List (Ty pqAtomicSig)}
    (s : Expr pqAtomicOps Γ m5SlotShadowStTy) : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy)) :=
  .fst (.snd (.snd (.snd s)))

@[expose, reducible] def slotSetHaltedAtomE {Γ : List (Ty pqAtomicSig)}
    (s : Expr pqAtomicOps Γ m5SlotShadowStTy) : Expr pqAtomicOps Γ m5SlotShadowStTy :=
  .pair (.fst s) (.pair (.bool true) (.snd (.snd s)))

@[expose] def slotConsNonB2AtomE {Γ : List (Ty pqAtomicSig)}
    (metaE : Expr pqAtomicOps Γ m5SlotMetaAtomTy)
    (rkE : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ m5SlotMetaAtomTy :=
  .pair (.fst metaE)
    (.pair (.fst (.snd metaE))
      (.pair (.fst (.snd (.snd metaE)))
        (.pair (.cons rkE (.fst (.snd (.snd (.snd metaE)))))
          (.snd (.snd (.snd (.snd metaE)))))))

@[expose] def isTargetB2RootKeyAtomE {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy)))
    (rkE : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ .bool :=
  liftExpr2
    (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero)))
    tkE rkE

/-! ## Section 2: Shared `pqxdhOps` Send, Recv Schedule Pre-Step, and Target-Forgery Blocks -/

/-- Shared clamped `pqxdhOps` send arm for `prfCkRecv` and `prfMkRecv`. -/
@[expose] def m5SlotSendKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5SlotResLegTy :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
    (.ret (.pair (.pair aNone (v mst)) (v metaV))) <|
  bindV (prepareAuthM5SendKC false S K_on K_ro opk (.bool false) mst x) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair aNone (v mst)) (v metaV))) fun p =>
  .ite (.and (.not (pmsIsIdeal (v p))) (isTargetB2RootKeyE (smTargetKey? (v metaV)) (.fst (pmsDrKey (v p)))))
    (.ret (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))) <|
  letV (smNonB2 (v metaV)) fun nonB2 =>
  bindV (finishUnifSendKC p mst nonB2) fun r =>
  .ret (.pair (.fst (v r)) (smUpd (v metaV) (nonB2 := .snd (v r))))

/-- Pure helper checking `tk? == some bk` in `pqxdhOps`. -/
@[expose] def optBKeyEqSomeE {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (bk : Expr pqxdhOps Γ bKeyTy) :
    Expr pqxdhOps Γ .bool :=
  eLet (.pair tk? bk) fun p =>
  eCaseOpt (.fst (v p)) (.bool false) fun tk => bKeyEq (v tk) (.snd (v p))

/-- Shared `pqPrimIface` receive-schedule pre-step for `prfCkRecv` and `prfMkRecv`.
    In the four target-slot hit branches, returns `some (schedRes, (meta', some drKey))`
    with `schedRes.1 = none`, deferring only `evalSlotTargetForged` to the caller. -/
@[expose] def evalSlotRecvSchedPreKC (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5SlotRecvPreTy :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     letV (.fst (v rDr)) fun drKey =>
     letV (.snd (v rDr)) fun roC' =>
     .ite (pmrIsUncorr (v p))
       (.ite (eAny K_ro (smNonB2 (v metaV)) fun rk => bytesBeq 32 (v rk) (.fst (v drKey)))
         (bindV (rootRoC K_ro st (.fst (v drKey)) (pmrDhR (v p))) fun rRk =>
          .ret (.some (.pair
            (.pair .none (.pair (v roC') (.pair (.snd (v rRk)) (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
            (.pair (v metaV) .none))))
         (letV (.inr (.pair (.fst (v drKey)) (pmrDhR (v p))) : Expr pqxdhOps _ bKeyTy) fun bk =>
          .ite (eAny K_on (smBornKeys (v metaV)) fun e => bKeyEq (v e) (v bk))
            (.ite (optBKeyEqSomeE (smTargetKey? (v metaV)) (v bk))
              (.ret (.some (.pair
                (.pair .none (.pair (v roC') (.pair (asRootRoCache (v st))
                  (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                (.pair (v metaV) (.some (v drKey))))))
              (bindV (rootRoC K_ro st (.fst (v drKey)) (pmrDhR (v p))) fun rRk =>
               .ret (.some (.pair
                 (.pair .none (.pair (v roC') (.pair (.snd (v rRk))
                   (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                 (.pair (v metaV) .none)))))
            (letV (.cons (v bk) (smBornKeys (v metaV))) fun born' =>
             letV (.add (smBornCount (v metaV)) (.nat 1)) fun bornCnt' =>
             .ite (natEq (smBornCount (v metaV)) (smCSlot (v metaV)))
               (bindV (samplePrim .bytes32) fun r =>
                letV (.cons (.pair (.pair (.fst (v drKey)) (pmrDhR (v p)))
                    (.pair (v r) (litB 32 []))) (asRootRoCache (v st))) fun rootC' =>
                .ret (.some (.pair
                  (.pair .none (.pair (v roC') (.pair (v rootC')
                    (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                  (.pair (smUpd (v metaV) (tk? := .some (v bk)) (born := v born') (bornCnt := v bornCnt'))
                    (.some (v drKey))))))
               (bindV (rootRoC K_ro st (.fst (v drKey)) (pmrDhR (v p))) fun rRk =>
                .ret (.some (.pair
                  (.pair .none (.pair (v roC') (.pair (.snd (v rRk))
                    (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
                  (.pair (smUpd (v metaV) (born := v born') (bornCnt := v bornCnt')) .none)))))))
       (.ite (isTargetB2RootKeyE (smTargetKey? (v metaV)) (.fst (v drKey)))
         (.ret .none)
         (bindV (rootRoC K_ro st (.fst (v drKey)) (pmrDhR (v p))) fun rRk =>
          letV (.fst (.fst (v rRk))) fun rk1 =>
          letV (.snd (.fst (v rRk))) fun ck1_0 =>
          letV (.snd (v rRk)) fun rootC' =>
          letV (smUpd (v metaV) (nonB2 := .cons (.fst (v drKey)) (smNonB2 (v metaV)))) fun meta' =>
          bindV (queryPrim .chainKdfSeed (v ck1_0)) fun mkSeed =>
          bindV (queryPrim .chainKdfNext (v ck1_0)) fun ck1_1 =>
          bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
            (.pair (.snd (.snd (v drKey))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
          caseOptV (v sp?)
            (.ret (.some (.pair
              (.pair .none (.pair (v roC') (.pair (v rootC')
                (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
              (.pair (v meta') .none))))
            fun sp =>
          bindV (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v sp)))) fun mk =>
          bindV (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
            (.pair (v mk) (.pair (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p)))))) fun dec? =>
          caseOptV (v dec?)
            (.ret (.some (.pair
              (.pair .none (.pair (v roC') (.pair (v rootC')
                (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
              (.pair (v meta') .none))))
            fun pt =>
          .ret (.some (.pair
            (.pair (.some (.pair (v drKey) (.pair (v rk1) (.pair (v ck1_1) (v pt)))))
              (.pair (v roC') (.pair (v rootC')
                (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
            (.pair (v meta') .none))))))
    fun s =>
      letV (iasDrKey (v s)) fun drKey =>
      .ite (pmrSameEph (v p))
        (bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
          (.pair (.snd (.snd (v drKey))) (pkmPqRatchetMsg (pmrMsg (v p))))) fun sp? =>
         caseOptV (v sp?)
           (.ret (.some (.pair
             (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
               (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
             (.pair (v metaV) .none))))
           fun sp =>
         .ite (.and (.and (sameSaltKeyE (.snd (v sp)) (iasSpqrSalt? (v s)))
                          (bytesBeq 8318 (pmrAd (v p)) (iasAd (v s))))
                    (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (v s))))
           (.ret (.some (.pair
             (.pair (.some (.pair (v drKey) (.pair (iasRk1 (v s))
               (.pair (iasCk1_1 (v s)) (iasMsgPlainWire (v s))))))
               (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                 (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
             (.pair (v metaV) .none))))
           (.ret (.some (.pair
             (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
               (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
             (.pair (v metaV) .none)))))
        (letV (.inl (.pair (iasSid (v s)) (pmrDhR (v p))) : Expr pqxdhOps _ bKeyTy) fun bk =>
         .ite (eAny K_on (smBornKeys (v metaV)) fun e => bKeyEq (v e) (v bk))
           (.ite (optBKeyEqSomeE (smTargetKey? (v metaV)) (v bk))
             (.ret (.some (.pair
               (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                 (.pair (m5Irc (v mst)) (m5Mkc (v mst))))))
               (.pair (v metaV) (.some (v drKey))))))
             (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
              .ret (.some (.pair
                (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                  (.pair (.snd (v rIrc)) (m5Mkc (v mst))))))
                (.pair (v metaV) .none)))))
           (letV (.cons (v bk) (smBornKeys (v metaV))) fun born' =>
            letV (.add (smBornCount (v metaV)) (.nat 1)) fun bornCnt' =>
            .ite (natEq (smBornCount (v metaV)) (smCSlot (v metaV)))
              (bindV (samplePrim .bytes32) fun r =>
               letV (.cons (.pair (.pair (iasSid (v s)) (pmrDhR (v p)))
                   (.pair (v r) (litB 32 []))) (m5Irc (v mst))) fun irc' =>
               .ret (.some (.pair
                 (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (v irc') (m5Mkc (v mst))))))
                 (.pair (smUpd (v metaV) (tk? := .some (v bk)) (born := v born') (bornCnt := v bornCnt'))
                   (.some (v drKey))))))
              (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
               .ret (.some (.pair
                 (.pair .none (.pair (asRoCache (v st)) (.pair (asRootRoCache (v st))
                   (.pair (.snd (v rIrc)) (m5Mkc (v mst))))))
                 (.pair (smUpd (v metaV) (born := v born') (bornCnt := v bornCnt')) .none))))))

/-- `pqPrimIface` translation of `evalSlotTargetForgedPrim`. -/
@[expose] def evalSlotTargetForgedPrimKC {Γ : List PT}
    (mkSeed : Expr pqxdhOps Γ (B 32))
    (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy) : Comp pqxdhOps pqPrimIface Γ .bool :=
  letV (.pair mkSeed (.pair drKey p)) fun args =>
  letV (.fst (v args)) fun ms =>
  letV (.fst (.snd (v args))) fun dk =>
  letV (.snd (.snd (v args))) fun pv =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
    (.pair (.snd (.snd (v dk))) (pkmPqRatchetMsg (pmrMsg (v pv))))) fun sp? =>
  caseOptV (v sp?) (.ret (.bool false)) fun sp =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v ms) (.snd (v sp)))) fun mk =>
  bindV (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
    (.pair (v mk) (.pair (pmrAd (v pv)) (pkmAeadCt (pmrMsg (v pv)))))) fun dec? =>
  .ret (isSomeE (v dec?))

/-- `pqPrfMkIface` translation of `evalSlotTargetForgedChal`. -/
@[expose] def evalSlotTargetForgedChalKC {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ .bool :=
  letV (.pair drKey p) fun args =>
  letV (.fst (v args)) fun dk =>
  letV (.snd (v args)) fun pv =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (queryPrim (.spqrInitRecv 32 authMaxWireLen)
    (.pair (.snd (.snd (v dk))) (pkmPqRatchetMsg (pmrMsg (v pv)))))) fun sp? =>
  caseOptV (v sp?) (.ret (.bool false)) fun sp =>
  bindV (queryDeriveMk (.snd (v sp))) fun mk =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
    (.pair (v mk) (.pair (pmrAd (v pv)) (pkmAeadCt (pmrMsg (v pv))))))) fun dec? =>
  .ret (isSomeE (v dec?))

/-- Complete clamped `pqPrimIface` recv arm for `prfCkRecv1KeyKindProg`. -/
@[expose] def m5SlotRecvPrimKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ m5SlotResLegTy :=
  bindV (prepareAuthM5RecvKC false S K_on opk mst x) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair aNone (v mst)) (v metaV))) fun p =>
  bindV (evalSlotRecvSchedPreKC K_on K_ro mst metaV p) fun pre? =>
  caseOptV (v pre?) (.ret (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))) fun pre =>
  letV (.fst (v pre)) fun schedRes =>
  letV (.fst (.snd (v pre))) fun meta' =>
  letV (.snd (.snd (v pre))) fun targetDk? =>
  bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
      evalSlotTargetForgedPrimKC (smMkSeed (v meta')) (v dk) (v p)) fun fS =>
  letV (pmrTag (v p)) fun tag =>
  bindV (finishAuthM5RecvKC false S K_on tag (v schedRes)) fun fin =>
  .ret (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS))))

/-- Complete clamped `pqPrfMkIface` recv arm for `prfMkRecv1KeyKindProg`. -/
@[expose] def m5SlotRecvChalKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Δ m5SlotResLegTy :=
  bindV (liftPrimComp (C := msgKeyPrfOracle) (prepareAuthM5RecvKC false S K_on opk mst x)) fun p? =>
  caseOptV (v p?) (.ret (.pair (.pair aNone (v mst)) (v metaV))) fun p =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (evalSlotRecvSchedPreKC K_on K_ro mst metaV p)) fun pre? =>
  caseOptV (v pre?) (.ret (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))) fun pre =>
  letV (.fst (v pre)) fun schedRes =>
  letV (.fst (.snd (v pre))) fun meta' =>
  letV (.snd (.snd (v pre))) fun targetDk? =>
  bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
      evalSlotTargetForgedChalKC (v dk) (v p)) fun fS =>
  letV (pmrTag (v p)) fun tag =>
  bindV (liftPrimComp (C := msgKeyPrfOracle) (finishAuthM5RecvKC false S K_on tag (v schedRes))) fun fin =>
  .ret (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS))))

/-! ## Section 3: Shared Atomic Wrappers & Clamped `init` / `handle` / `finish` -/

/-- Synchronizes `roBothAvlTy` after a lifted `m5SlotResLegTy` step and reattaches `meta'`. -/
@[expose] def slotSyncMetaC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps I Γ (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .bind (.ret (.pair resE roBothE))
    (.bind (syncM5ShadowRespC (I := I) cap (.fst (.fst .v0)) (.snd .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v1))))))

/-- Shared atomic `roQuery` arm (`O(log cap)`), leaving `meta` unchanged. -/
@[expose] def slotRoArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps A.toIface (PB 192 :: m5SlotShadowStTy :: Γ)
      (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .bind (roM5ShadowArmC A false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))

/-- Shared atomic `roRootQuery` arm (`O(log cap)`), halting on `isTargetB2RootKey` and
    otherwise prepending `rk` to `nonB2RootKeys`. -/
@[expose] def slotRoRootArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps A.toIface (.prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ)
      (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .ite (isTargetB2RootKeyAtomE (slotTargetKeyAtomE .v1) (.fst .v0))
    (.ret (.pair aNoneAtomicE (slotSetHaltedAtomE .v1)))
    (.bind (roRootM5ShadowArmC A false cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (slotConsNonB2AtomE (.snd .v2) (.fst .v1))))))

/-- Shared atomic base-query arm wrapper over `pqAuthPrimIface`. -/
@[expose] def slotBaseArmPrimC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (embedTy arg :: m5SlotShadowStTy :: Γ)
      (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .bind (liftM5Comp1 tlAuthPrim
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (.fst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))

/-- Shared atomic base-query arm wrapper over `pqPrfMkIface`. -/
@[expose] def slotBaseArmChalC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqPrfMkIface (embedTy arg :: m5SlotShadowStTy :: Γ)
      (.prod authRespAtomicTy m5SlotShadowStTy) :=
  .bind (liftM5PrimChal1 tlPrfMk
      (letV (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step mst x)
      (.pair (.fst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotSendKC`. -/
@[expose] def m5SlotSendClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] m5SlotResLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  m5SlotSendKC S K_on K_ro opk mst metaV x

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotRecvPrimKC`. -/
@[expose] def m5SlotRecvPrimClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] m5SlotResLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  m5SlotRecvPrimKC S K_on K_ro opk mst metaV x

/-- Closed 1-argument `pqxdhOps` wrapper for `m5SlotRecvChalKC`. -/
@[expose] def m5SlotRecvChalClosedKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] m5SlotResLegTy :=
  letV (.fst (.fst (.var .zero))) fun mst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun metaV =>
  letV (.snd (.var (.succ (.succ .zero)))) fun x =>
  m5SlotRecvChalKC S K_on K_ro opk mst metaV x

/-! ### `prfCkRecv1KeyKindProg` -/

/-- `pqxdhOps` clamped init for `prfCkRecv1KeyKindProg` (samples `cSlot` in `min b.q_total S.N_recv_tot`). -/
@[expose] def prfCkRecvInitLegC (S : Setup) (b : QueryBudget) :
    Comp pqxdhOps pqPrimIface [.prod (B 32) (B 32)] (.prod authM5StateTy m5SlotMetaTy) :=
  bindV (samplePrim (.index (min b.q_total S.N_recv_tot))) fun cSlot =>
  bindV (samplePrim .bool) fun secb =>
  .ret (.pair (emptyAuthM5StateE (v secb))
    (emptyM5SlotMetaE (v cSlot) (.fst (.var (.succ (.succ .zero))))))

/-- Atomic init for `prfCkRecv1KeyKindProg`. -/
@[expose] def prfCkRecvKindInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit m5SlotShadowStTy) :=
  .bind (mapComp tlAuthPrim (prfCkRecvInitLegC S b))
    (.ret (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0))))

/-- Atomic handler for `prfCkRecv1KeyKindProg`. -/
@[expose] def prfCkRecvKindHandleC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStTy) :=
  let sendArm (opk : Bool) :
      Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStTy) :=
    .bind (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
  let recvArm (opk : Bool) :
      Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStTy) :=
    .bind (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
  .ite (slotHaltedAtomE .v0)
    (.ret (.pair aNoneAtomicE .v0))
    (dispatchAuthQ .v1
      (slotBaseArmPrimC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
      (slotBaseArmPrimC (fun mst u => m5CorruptB false F.K_on mst u))
      (slotBaseArmPrimC (fun mst x => m5GenSpkB false F.K_on mst x))
      (slotBaseArmPrimC (fun mst x => m5GenOpkB false F.K_on mst x))
      (sendArm true)
      (sendArm false)
      (recvArm true)
      (recvArm false)
      (slotRoArmC aiAuthPrim F.K_cap)
      (slotRoRootArmC aiAuthPrim F.K_cap)
      (.ret (.pair aNoneAtomicE .v1))
      (slotBaseArmPrimC (fun mst sk => m5RegisterB false mst sk)))

/-- Atomic finish for `prfCkRecv1KeyKindProg` (projects `forgedSlot`). -/
@[expose] def prfCkRecvKindFinishC :
    Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStTy, .bool] .bool :=
  .ret (slotForgedAtomE .v0)

/-- Kind-split `CostedReduction` for the recv-side `PrfChainKey` slot reduction (`ckRecv`). -/
@[expose] def prfCkRecv1KeyKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ      := m5SlotShadowStTy
    init   := prfCkRecvKindInitC S b
    handle := prfCkRecvKindHandleC S F
    finish := prfCkRecvKindFinishC }

/-! ### `prfMkRecv1KeyKindProg` -/

/-- `pqxdhOps` clamped init for `prfMkRecv1KeyKindProg` (samples `cSlot` in `min b.q_total S.N_recv_tot`). -/
@[expose] def prfMkRecvInitLegC (S : Setup) (b : QueryBudget) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [.unit]
      (.prod authM5StateTy m5SlotMetaTy) :=
  bindV (sampleChal (C := msgKeyPrfOracle) (.index (min b.q_total S.N_recv_tot))) fun cSlot =>
  bindV (sampleChal (C := msgKeyPrfOracle) .bool) fun secb =>
  .ret (.pair (emptyAuthM5StateE (v secb))
    (emptyM5SlotMetaE (v cSlot) (litB 32 [])))

/-- Atomic init for `prfMkRecv1KeyKindProg`. -/
@[expose] def prfMkRecvKindInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit m5SlotShadowStTy) :=
  .bind (mapComp tlPrfMk (prfMkRecvInitLegC S b))
    (.ret (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0))))

/-- Atomic handler for `prfMkRecv1KeyKindProg`. -/
@[expose] def prfMkRecvKindHandleC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStTy) :=
  let sendArm (opk : Bool) :
      Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStTy) :=
    .bind (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
  let recvArm (opk : Bool) :
      Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStTy) :=
    .bind (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
  .ite (slotHaltedAtomE .v0)
    (.ret (.pair aNoneAtomicE .v0))
    (dispatchAuthQ .v1
      (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
      (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u))
      (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x))
      (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x))
      (sendArm true)
      (sendArm false)
      (recvArm true)
      (recvArm false)
      (slotRoArmC aiPrfMk F.K_cap)
      (slotRoRootArmC aiPrfMk F.K_cap)
      (.ret (.pair aNoneAtomicE .v1))
      (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk)))

/-- Atomic finish for `prfMkRecv1KeyKindProg` (projects `forgedSlot`). -/
@[expose] def prfMkRecvKindFinishC :
    Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStTy, .bool] .bool :=
  .ret (slotForgedAtomE .v0)

/-- Kind-split `CostedReduction` for the recv-side `PrfMsgKeys` slot reduction (`mkRecv`). -/
@[expose] def prfMkRecv1KeyKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool :=
  let F := AuthKindFuels.ofBudget S b
  { σ      := m5SlotShadowStTy
    init   := prfMkRecvKindInitC S b
    handle := prfMkRecvKindHandleC S F
    finish := prfMkRecvKindFinishC }

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
