/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoist -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Building Blocks for Audit M5 Kind-Split `ReductionDsl` Programs

Provides the `pow8`-hoisted counterparts of the five wire-scanning / ideal-session-handling
building blocks in `AuthM5KBase`:

* `prepareAuthM5SendHC`: swaps the five wire-key scans (`findHonestC`, `koskBundleOkC`,
  `resolveSigPkC`, `checkBundleProvenanceExactC`, `checkBundleSpkHonIdealC`) to their
  `AuthPrfHoist.*HC` hoisted counterparts; same return type `.opt preparedM5SendTy`.
* `finishAuthM5SendNoPHC`: computes `finishAuthM5SendNoPE`, and when `pmsIsIdeal p = true`,
  evaluates `pow8` once on the peer keys `(pkbIkB, pkbSpkB, pkbOpkB?)` and conses the shadow
  entry onto `sh : idealShadowTy`.
* `finishNonIdealSendHC` & `finishUnifSendHC`: hoisted send tails threading `sh : idealShadowTy`.
* `prepareAuthM5RecvHC`: scans `sh : idealShadowTy` with `matchIdealHC` and projects `.fst`;
  same return type `.opt preparedM5RecvTy`.

Non-session arms (`m5InitPrin1KeyB`..`m5RegisterB`, `roM5ShadowArmC`, `roRootM5ShadowArmC`),
`finishAuthM5RecvKC`, cache evaluators, and `finalizeAuthM5ClosedKC` are reused verbatim via
`AuthShadowWrapH.{shadowArmC, shadowFstC, shadowInitC, shadowBindC, shadowBind2C}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp pqAtomicSig)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV findMV
  eCaseOpt eFind eAny bytesLen bytesBeq u32OfNat u32Beq
  samplePrim queryPrim
  drKeyTy msgKeysTy idealShadowTy
  sendQTy recvQTy recvFinishTagTy
  peSecIKA0 peIkAPk peCorrupted
  sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeOpkSk oeOpkPk oeConsumed
  pkbIkB pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt
  pkmHdr pkmEphAPk pkmPqRatchetMsg
  rkrMk iasMk iasEphAPk
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asRoCache asRootRoCache
  ahsBase ahsRecvKemRecs ahsUpd
  aNone
  natEq nat2Eq nat3Eq optU32Eq sidEq isSomeE optSnd
  encEC encKEM firstMsgADE buildSecretsE kyberCheckE
  findHonestC findHonestHC koskBundleOkHC koskSenderOkC resolveSigPkHC
  hkdfRoC rootRoC checkBundleProvenanceExactHC checkBundleSpkHonIdealHC
  matchIdealHC catB takeKB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Base authM5ShadowStTy
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEkAPk pmsKemCt
  pmsEphAPk pmsSpqrCoins pmsDrKey pmsRk1 pmsCk1_0 pmsMsgPlain
  m5PersistPreparedSendE finishAuthM5SendNoPE preparedM5RecvTy)

/-- Atomic `idealShadowTy` type matching `AuthCoreKArmsH.shA`. -/
@[reducible, expose] def shA : Ty pqAtomicSig := embedTy idealShadowTy

/-- Atomic M5 shadow state extended with the hoisted `idealShadowTy` `pow8` shadow. -/
@[reducible, expose] def authM5ShadowStHTy : Ty pqAtomicSig := .prod authM5ShadowStTy shA

/-- Hoisted `pqxdhOps` translation of `prepareAuthM5SendPrim checkAuth idealFreshAead`. -/
@[expose] def prepareAuthM5SendHC (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT}
    (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5SendTy) :=
  letV idealFreshAead fun idAead =>
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret .none) body else id) <|
  letV (.fst (v x)) fun u =>
  letV (.fst (.snd (v x))) fun i =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then (.inl (.pair (v u) (v i)) : Expr pqxdhOps _ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
        else .inr (.inl (.pair (v u) (v i)))) fun sid =>
  .ite (.not (natEq (bytesLen authMaxMsgLen (v m0)) (bytesLen authMaxMsgLen (v m1)))) (.ret .none) <|
  .ite (eAny K_on (asUsedSendSessions (v st)) fun e => sidEq (v e) (v sid)) (.ret .none) <|
  caseOptV (eFind K_on (asPrincipals (v st)) fun e => natEq (.fst (v e)) (v u)) (.ret .none) fun uPair =>
  letV (.snd (v uPair)) fun uE =>
  bindV (findHonestHC S K_on st (pkbIkB (v bu))) fun pp =>
  letV (eCaseOpt (v pp) (.bool false) fun pP => .not (peCorrupted (.snd (v pP)))) fun isFresh =>
  .ite (.and (.not (v isFresh)) (.not (bytesBeq authMaxMsgLen (v m0) (v m1)))) (.ret .none) <|
  letV (.ite (v isFresh)
      (.ite (v idAead) (v m0) (.ite (asSecb (v st)) (v m1) (v m0)))
      (v m0)) fun msgPlain =>
  bindV (koskBundleOkHC S K_on st bu) fun koskOk =>
  .ite (.not (v koskOk)) (.ret .none) <|
  bindV (samplePrim .bytes32) fun ekASk =>
  bindV (samplePrim .bytes32) fun kemCoins =>
  bindV (samplePrim .bytes32) fun ephASk =>
  bindV (samplePrim .bytes32) fun spqrCoins =>
  bindV (resolveSigPkHC S K_on st (pkbIkB (v bu))) fun sigPkB =>
  bindV (queryPrim (.sigVerify 33)
    (.pair (v sigPkB) (.pair (encEC (pkbSpkB (v bu))) (pkbSpkSig (v bu))))) fun vSpk =>
  bindV (queryPrim (.sigVerify 1569)
    (.pair (v sigPkB) (.pair (encKEM (pkbPqspkB (v bu))) (pkbPqspkSig (v bu))))) fun vPq =>
  .ite (.not (.and (v vSpk) (v vPq))) (.ret .none) <|
  bindV (queryPrim .kemEncaps (.pair (pkbPqspkB (v bu)) (v kemCoins))) fun enc? =>
  caseOptV (v enc?) (.ret .none) fun enc =>
  letV (.fst (v enc)) fun ss =>
  letV (.snd (v enc)) fun kemCt =>
  bindV (queryPrim .x25519Base (v ekASk)) fun ekAPk =>
  bindV (checkBundleProvenanceExactHC S K_on st bu) fun prov =>
  bindV (checkBundleSpkHonIdealHC S K_on st bu) fun spkHonIdeal =>
  letV (boolOr (v isFresh) (.and (.and (isSomeE (v pp)) (v spkHonIdeal)) (.snd (.snd (v prov)))))
    fun isIdeal =>
  bindV (queryPrim .x25519 (.pair (peSecIKA0 (v uE)) (pkbSpkB (v bu)))) fun dh1 =>
  bindV (queryPrim .x25519 (.pair (v ekASk) (pkbIkB (v bu)))) fun dh2 =>
  bindV (queryPrim .x25519 (.pair (v ekASk) (pkbSpkB (v bu)))) fun dh3 =>
  bindV (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun oP =>
    bindV (queryPrim .x25519 (.pair (v ekASk) (.snd (v oP)))) fun d4 =>
      .ret (.some (v d4))) fun dh4? =>
  letV (buildSecretsE (v dh1) (v dh2) (v dh3) (v dh4?) (v ss)) fun secrets =>
  bindV (.ite (v isIdeal)
      (bindV (samplePrim .drKey96) fun dk => .ret (.pair (v dk) (asRoCache (v st))))
      (hkdfRoC K_ro st (v secrets))) fun drPair =>
  bindV (queryPrim .x25519Base (v ephASk)) fun ephAPk =>
  bindV (queryPrim .x25519 (.pair (v ephASk) (pkbSpkB (v bu)))) fun dhR =>
  bindV (.ite (v isIdeal)
      (bindV (samplePrim .bytes32) fun r =>
       bindV (samplePrim .bytes32) fun c =>
         .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))
      (rootRoC K_ro st (.fst (.fst (v drPair))) (v dhR))) fun rkPair =>
  .ret (.some (.pair (v sid) (.pair (v uE) (.pair (v pp)
    (.pair (.pair (v isFresh) (.pair (v isIdeal) (v prov)))
      (.pair (v bu) (.pair (.pair (v m0) (v m1))
        (.pair (.pair (v ekASk) (.pair (v ekAPk) (.pair (v ss) (.pair (v kemCt)
            (.pair (v ephASk) (.pair (v ephAPk) (v spqrCoins)))))))
          (.pair (.fst (v drPair))
            (.pair (.fst (v rkPair))
              (.pair (v msgPlain) (.pair (.snd (v drPair)) (.snd (v rkPair))))))))))))))

/-- Hoisted shadow-updating counterpart of `finishAuthM5SendNoPE`: returns `(rsm, sh')` where
    `sh'` conses `(newIas, (pow8 ikB, pow8 spkB, map pow8 opkB?))` onto `sh` iff
    `pmsIsIdeal p = true`. -/
@[expose] def finishAuthM5SendNoPHC {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    Comp pqxdhOps pqPrimIface Γ (.prod RSM5 idealShadowTy) :=
  letV (.pair p (.pair mst (.pair sh (.pair mkSeed (.pair ck1_1 (.pair spqrSalt?
      (.pair pqMsg (.pair mk (.pair ad (.pair aeadCt msgPlain)))))))))) fun args =>
  letV (.fst (v args)) fun pV =>
  letV (.fst (.snd (v args))) fun mV =>
  letV (.fst (.snd (.snd (v args)))) fun shV =>
  letV (.fst (.snd (.snd (.snd (v args))))) fun msV =>
  letV (.fst (.snd (.snd (.snd (.snd (v args)))))) fun c1V =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v args))))))) fun saltV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))) fun pqV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))) fun mkV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))))) fun adV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))))) fun ctV =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))))) fun mpV =>
  letV (finishAuthM5SendNoPE (v pV) (v msV) (v c1V) (v saltV) (v pqV) (v mkV)
      (v adV) (v ctV) (v mpV) (v mV)) fun rsm =>
  .ite (pmsIsIdeal (v pV))
    (letV (pmsBundle (v pV)) fun bu =>
     bindV (queryPrim .pow8 (pkbIkB (v bu))) fun pIk =>
     bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun pSpk =>
     bindV (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun o =>
       bindV (queryPrim .pow8 (.snd (v o))) fun q => .ret (.some (v q))) fun pOpk? =>
     letV (iasMk (pmsSid (v pV)) (peIkAPk (pmsUEntry (v pV))) (pkbIkB (v bu)) (pkbSpkB (v bu))
       (optSnd (pkbOpkB? (v bu))) (pmsEkAPk (v pV)) (pkbPqspkB (v bu)) (pmsKemCt (v pV))
       (pmsEphAPk (v pV)) (v saltV) (v pqV) (v adV) (v ctV) (v mpV) (pmsDrKey (v pV))
       (pmsRk1 (v pV)) (pmsCk1_0 (v pV)) (v msV) (v c1V) (v mkV)) fun newIas =>
     .ret (.pair (v rsm)
       (.cons (.pair (v newIas) (.pair (v pIk) (.pair (v pSpk) (v pOpk?)))) (v shV))))
    (.ret (.pair (v rsm) (v shV)))

/-- Hoisted shadow-updating counterpart of `finishNonIdealSendKC`. -/
@[expose] def finishNonIdealSendHC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSM5 idealShadowTy) :=
  bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun mkSeed =>
  bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun ck1_1 =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v sh))) fun sp =>
  letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
    (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (.fst (.snd (v sp))))) fun mk =>
  bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
    (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct =>
  finishAuthM5SendNoPHC (v p) (v mkSeed) (v ck1_1) (.fst (.snd (v sp)))
    (.snd (.snd (v sp))) (v mk) (v ad) (v ct) (pmsMsgPlain (v p)) (v mst) (v sh)

/-- Hoisted shadow-updating counterpart of `finishUnifSendKC` (returns `(((resp, mst'), nonB2'), sh')`). -/
@[expose] def finishUnifSendHC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod (.prod RSM5 (.list (B 32))) idealShadowTy) :=
  letV (.ite (pmsIsIdeal (v p)) (v nonB2) (.cons (.fst (pmsDrKey (v p))) (v nonB2))) fun nonB2' =>
  bindV (.ite (pmsIsIdeal (v p))
      (bindV (samplePrim .bytes32) fun ms =>
       bindV (samplePrim .bytes32) fun cn => .ret (.pair (v ms) (v cn)))
      (bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun ms =>
       bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun cn => .ret (.pair (v ms) (v cn)))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v nonB2')) (v sh))) fun sp =>
  letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
    (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
  .ite (pmsIsIdeal (v p))
    (bindV (samplePrim .msgKeys80) fun mk =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen 8184)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct0 =>
     bindV (samplePrim .bytes32) fun t =>
     letV (catB 8184 8
         (Expr.op (O := pqxdhOps) (Sum.inl (.take 8184))
           (.pair (.sub (bytesLen 8184 (v ct0)) (.nat 8)) (v ct0)))
         (takeKB 32 8 (v t))) fun aeadCt =>
     bindV (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v aeadCt)
       (pmsMsgPlain (v p)) (v mst) (v sh)) fun rsh =>
     .ret (.pair (.pair (.fst (v rsh)) (v nonB2')) (.snd (v rsh))))
    (bindV (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckP)) (.fst (.snd (v sp))))) fun mk =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct =>
     bindV (finishAuthM5SendNoPHC (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v ct)
       (pmsMsgPlain (v p)) (v mst) (v sh)) fun rsh =>
     .ret (.pair (.pair (.fst (v rsh)) (v nonB2')) (.snd (v rsh))))

/-- Hoisted `pqxdhOps` translation of `prepareAuthM5RecvOPKPrim` / `prepareAuthM5RecvNoOPKPrim`,
    scanning `sh : idealShadowTy` with `matchIdealHC` and projecting `.fst`. -/
@[expose] def prepareAuthM5RecvHC (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5RecvTy) :=
  letV (m5Hyb (v mst)) fun hst =>
  letV (ahsBase (v hst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret .none) body else id) <|
  letV (.snd (.snd (.snd (v x)))) fun msg =>
  letV (pkmHdr (v msg)) fun hdr =>
  letV (.pair (.fst (v x)) (.pair (.fst (.snd (v x))) (.fst (.snd (.snd (v x)))))) fun kjo =>
  .ite (.not (.and (.and (.and (.and (.and
      (u32Beq (hdrSpkId (v hdr)) (u32OfNat (.fst (.snd (v x)))))
      (u32Beq (hdrPqspkId (v hdr)) (u32OfNat (.fst (.snd (v x))))))
      (optU32Eq (hdrOpkId? (v hdr))
        (if opk then .some (u32OfNat (.fst (.snd (.snd (v x))))) else .none)))
      (natEq (bytesLen 32 (hdrIkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (hdrEkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (pkmEphAPk (v msg))) (.nat 32))))
    (.ret .none) <|
  .ite (eAny K_on (if opk then asUsedRecvOPK (v st) else asUsedRecvNoOPK (v st))
      fun e => nat3Eq (v e) (v kjo))
    (.ret .none) <|
  bindV (koskSenderOkC S K_on st (hdrIkAPk (v hdr))) fun koskOk =>
  .ite (.not (v koskOk)) (.ret .none) <|
  caseOptV (eFind K_on (asPrincipals (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret .none) fun kPair =>
  caseOptV (eFind K_on (asSpkBundles (v st)) fun e =>
      nat2Eq (.fst (v e)) (.pair (.fst (v x)) (.fst (.snd (v x)))))
    (.ret .none) fun bPair =>
  letV (.snd (v kPair)) fun kE =>
  letV (.snd (v bPair)) fun bE =>
  letV (kyberCheckE K_on (asUsedKyberTriples (v st)) (.pair (.fst (v x)) (.pair (hdrPqspkId (v hdr))
      (.pair (hdrSpkId (v hdr)) (hdrEkAPk (v hdr)))))) fun kc =>
  if opk then
    caseOptV (eFind K_on (asOpkEntries (v st)) fun e => nat3Eq (.fst (v e)) (v kjo))
      (.ret .none) fun oPair =>
    letV (.snd (v oPair)) fun oE =>
    .ite (oeConsumed (v oE)) (.ret .none) <|
    bindV (queryPrim .isCanonical (hdrEkAPk (v hdr))) fun can =>
    bindV (queryPrim .isCanonical (pkmEphAPk (v msg))) fun canE =>
    .ite (boolOr (boolOr (.not (.fst (v kc))) (.not (v can))) (.not (v canE)))
      (.ret .none) <|
    bindV (queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdrKemCt (v hdr)))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    letV (rkrMk (.fst (v x)) (.fst (.snd (v x))) (sbPqspkPk (v bE)) (sbPqspkSk (v bE))
        (hdrKemCt (v hdr)) (v ss)) fun rRec =>
    letV (ahsUpd (v hst) (recvR := .cons (v rRec) (ahsRecvKemRecs (v hst)))) fun hstDec =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrIkAPk (v hdr)))) fun dh1 =>
    bindV (queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdrEkAPk (v hdr)))) fun dh2 =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrEkAPk (v hdr)))) fun dh3 =>
    bindV (queryPrim .x25519 (.pair (oeOpkSk (v oE)) (hdrEkAPk (v hdr)))) fun dh4 =>
    letV (buildSecretsE (v dh1) (v dh2) (v dh3) (.some (v dh4)) (v ss)) fun secrets =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
    bindV (findHonestC S K_on st (hdrIkAPk (v hdr))) fun snd? =>
    letV (eCaseOpt (v snd?) (.bool false) fun sP => .not (peCorrupted (.snd (v sP))))
      fun isUncorr =>
    letV (peIkAPk (v kE)) fun ikBPk =>
    letV (sbSpkPk (v bE)) fun spkBPk =>
    letV (.some (oeOpkPk (v oE)) : Expr pqxdhOps _ (.opt (B 32))) fun opkBPk? =>
    letV (sbPqspkPk (v bE)) fun pqspkBPk =>
    bindV (findMV (min K_on S.N_dh) (v sh) fun s =>
        matchIdealHC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun m2 =>
    letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun matched? =>
    bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
        bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
        bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
        .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
    letV (firstMsgADE (hdrIkAPk (v hdr)) (peIkAPk (v kE)) (pkmEphAPk (v msg))
        (pkmPqRatchetMsg (v msg))) fun ad =>
    letV (.inl (.pair (v kjo) (.pair (v kE) (.pair (v bE) (.pair (v oE)
        (.pair (.snd (v kc)) (.pair (v msg) (v hstDec))))))) : Expr pqxdhOps _ recvFinishTagTy)
      fun fTag =>
    .ret (.some (.pair (v kE) (.pair (v bE) (.pair (v opkBPk?)
      (.pair (v secrets) (.pair (v dhR) (.pair (v ad) (.pair (v msg) (.pair (v isUncorr)
        (.pair (v matched?) (.pair (v sameEph) (.pair (v hstDec) (v fTag)))))))))))))
  else
    bindV (queryPrim .isCanonical (hdrEkAPk (v hdr))) fun can =>
    bindV (queryPrim .isCanonical (pkmEphAPk (v msg))) fun canE =>
    .ite (boolOr (boolOr (.not (.fst (v kc))) (.not (v can))) (.not (v canE)))
      (.ret .none) <|
    bindV (queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdrKemCt (v hdr)))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    letV (rkrMk (.fst (v x)) (.fst (.snd (v x))) (sbPqspkPk (v bE)) (sbPqspkSk (v bE))
        (hdrKemCt (v hdr)) (v ss)) fun rRec =>
    letV (ahsUpd (v hst) (recvR := .cons (v rRec) (ahsRecvKemRecs (v hst)))) fun hstDec =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrIkAPk (v hdr)))) fun dh1 =>
    bindV (queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdrEkAPk (v hdr)))) fun dh2 =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrEkAPk (v hdr)))) fun dh3 =>
    letV (buildSecretsE (v dh1) (v dh2) (v dh3) .none (v ss)) fun secrets =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
    bindV (findHonestC S K_on st (hdrIkAPk (v hdr))) fun snd? =>
    letV (eCaseOpt (v snd?) (.bool false) fun sP => .not (peCorrupted (.snd (v sP))))
      fun isUncorr =>
    letV (peIkAPk (v kE)) fun ikBPk =>
    letV (sbSpkPk (v bE)) fun spkBPk =>
    letV (.none : Expr pqxdhOps _ (.opt (B 32))) fun opkBPk? =>
    letV (sbPqspkPk (v bE)) fun pqspkBPk =>
    bindV (findMV (min K_on S.N_dh) (v sh) fun s =>
        matchIdealHC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun m2 =>
    letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun matched? =>
    bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
        bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
        bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
        .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
    letV (firstMsgADE (hdrIkAPk (v hdr)) (peIkAPk (v kE)) (pkmEphAPk (v msg))
        (pkmPqRatchetMsg (v msg))) fun ad =>
    letV (.inr (.pair (v kjo) (.pair (v kE) (.pair (v bE)
        (.pair (.snd (v kc)) (.pair (v msg) (v hstDec)))))) : Expr pqxdhOps _ recvFinishTagTy)
      fun fTag =>
    .ret (.some (.pair (v kE) (.pair (v bE) (.pair (v opkBPk?)
      (.pair (v secrets) (.pair (v dhR) (.pair (v ad) (.pair (v msg) (.pair (v isUncorr)
        (.pair (v matched?) (.pair (v sameEph) (.pair (v hstDec) (v fTag)))))))))))))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH
