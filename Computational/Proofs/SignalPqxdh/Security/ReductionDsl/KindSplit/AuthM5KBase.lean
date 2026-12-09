/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK -- proof-setup: allow-public-import

/-!
# Shared Audit M5 Kind-Split `ReductionDsl` Building Blocks

Provides the shared M5 state representation (`authM5StateTy`, `authM5ShadowStTy`), AVL-shadowed
`roQuery` / `roRootQuery` arms (`roM5ShadowArmC`, `roRootM5ShadowArmC`) and post-step shadow sync
(`syncM5ShadowRespC`), shared one-key base handlers (`m5OtherArmB`), shared clamped M5 send/recv
prepare and finish blocks (`prepareAuthM5SendKC`, `finishAuthM5SendNoPE`, `finishNonIdealSendKC`,
`finishUnifSendKC`, `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`), cache evaluators
(`evalIdealRootCacheKC`, `evalMkSaltCacheKC`, `evalCorruptedTailKC`, `evalRecvScheduleG3_7KC`),
and `finalizeAuthM5HybKC` / `finalizeAuthM5ClosedKC` reused across all six Audit M5 reductions
(`ckSend`, `mkSend`, `ckRecv`, `mkRecv`, `cpa`, `int`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse SessionId
  PreKeyBundleInput PreKeyMsg DRKey MessageKeys authMaxMsgLen authMaxWireLen authMaxAdLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle B U32)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB drKeyT)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy embedVal mapExpr mapComp compRename
  tlAuthPrim tlPrfMk tlPrfHmac aiAuthPrim aiPrfMk aiPrfHmac)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr boolBeq bindV letV caseOptV caseSumV findMV anyMV consumeFirstMV
  eLet eCaseOpt eCaseSum eFind eAny eMap litB bytesLen bytesBeq u32OfNat u32Beq
  samplePrim sampleChal queryPrim
  preKeyBundleTy preKeyBundleToVal preKeyMsgTy preKeyMsgToVal sessionIdTy sessionIdToVal
  drKeyTy drKeyToVal msgKeysTy msgKeysToVal authRespTy authRespToVal
  principalEntryTy principalEntryToVal spkBundleEntryTy spkBundleEntryToVal
  opkEntryTy opkEntryToVal idealAuthSessionTy idealAuthSessionToVal
  authStateTy authStateToVal authHybridStateTy authHybridStateToVal
  sendQTy recvQTy recvFinishTagTy
  peSecIKA0 peIkAPk peSecIKAsign peCorrupted peMk peUpd
  sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk sbMk
  oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt hdMk
  pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt pmMk
  buMk seMk soMk snoMk roMk rnoMk soMarkMatched snoMarkMatched ikrMk rkrMk iasMk
  iasSid iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasMsgKeys
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsUpd
  emptyAuthHybridStE aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh
  aRecvHonest aRecvUnfresh
  natEq nat2Eq nat3Eq optU32Eq sidEq saltBytesE isSomeE optFst optSnd
  encEC encKEM firstMsgADE buildSecretsE kyberCheckE
  findHonestC koskBundleOkC koskSenderOkC resolveSigPkC hkdfRoC rootRoC
  checkBundleProvenanceExactC checkBundleSpkHonIdealC
  matchSentOPKC matchSentNoOPKC matchIdealAuthHandshakeC
  allHonestEcPksAuthDslK hasDuplicateBytesDsl hasBadSigAuthDsl
  hasKemPkCollisionAuthDsl hasBadKemShCrRecordsDsl notAllChallengedCleanDsl)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE roListAtomicTy roRootListAtomicTy
  authRespAtomicTy liftExpr1 liftExpr2 aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE
  roShadowStepC roRootShadowStepC syncRoBothC AuthRoBothValid)
open _root_.Proofs.SignalPqxdh.Security (AuthM5State PreparedAuthM5Send PreparedAuthM5Recv
  AuthM5RecvTag AuthM5RecvScheduleRes BKey MkKey)

/-! ## Section 1: `AuthM5State` DSL Types, Projections, and Value Encoders -/

abbrev roCacheLegTy : PT := .list (.prod (B 192) drKeyTy)
abbrev rootRoCacheLegTy : PT := .list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))
abbrev idealRootCacheTy : PT := .list (.prod (.prod sessionIdTy (B 32)) (.prod (B 32) (B 32)))
abbrev m5MkSaltCacheTy : PT := .list (.prod (.prod sessionIdTy (B 32)) msgKeysTy)
abbrev authM5StateTy : PT := .prod authHybridStateTy (.prod idealRootCacheTy m5MkSaltCacheTy)
abbrev RSM5 : PT := .prod authRespTy authM5StateTy

abbrev bKeyTy : PT := .sum (.prod sessionIdTy (B 32)) (.prod (B 32) (B 32))
abbrev mkKeyTy : PT := .prod bKeyTy (B 32)

@[expose, simp] def idealRootCacheToVal {S : Setup}
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes))) : idealRootCacheTy.denote :=
  irc.map (fun ((sid, dh), out) => ((sessionIdToVal sid, dh), out))

@[expose, simp] def m5MkSaltCacheToVal {S : Setup}
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) : m5MkSaltCacheTy.denote :=
  mkc.map (fun ((sid, salt), mk) => ((sessionIdToVal sid, salt.toList), msgKeysToVal mk))

@[expose, simp] def authM5StateToVal {S : Setup} (mst : AuthM5State S) : authM5StateTy.denote :=
  (authHybridStateToVal mst.hyb,
    (idealRootCacheToVal mst.idealRootCache, m5MkSaltCacheToVal mst.mkSaltCache))

@[expose, simp] def bKeyToVal {S : Setup} : BKey S → bKeyTy.denote
  | .inl (sid, dh) => .inl (sessionIdToVal sid, dh)
  | .inr (rk, dh)  => .inr (rk, dh)

@[expose, simp] def mkKeyToVal {S : Setup} (k : MkKey S) : mkKeyTy.denote :=
  (bKeyToVal k.1, k.2.toList)

@[expose, reducible] def m5Hyb {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ authHybridStateTy := .fst m
@[expose, reducible] def m5Irc {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ idealRootCacheTy := .fst (.snd m)
@[expose, reducible] def m5Mkc {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ m5MkSaltCacheTy := .snd (.snd m)
@[expose, reducible] def m5Base {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ authStateTy := ahsBase (m5Hyb m)

@[expose, reducible] def m5Upd {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy)
    (hyb : Expr pqxdhOps Γ authHybridStateTy := m5Hyb m)
    (irc : Expr pqxdhOps Γ idealRootCacheTy := m5Irc m)
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy := m5Mkc m) :
    Expr pqxdhOps Γ authM5StateTy :=
  .pair hyb (.pair irc mkc)

@[expose, reducible] def m5SetBase {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy)
    (base' : Expr pqxdhOps Γ authStateTy) : Expr pqxdhOps Γ authM5StateTy :=
  m5Upd m (hyb := ahsUpd (m5Hyb m) (base := base'))

@[expose] def m5EraseEventsE {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ authM5StateTy :=
  eLet m fun m =>
  eLet (m5Base (v m)) fun st =>
    m5SetBase (v m) (stUpd (v st) (sOE := .nil) (sNE := .nil) (rOE := .nil) (rNE := .nil))

@[expose] def emptyAuthM5StateE {Γ : List PT} (secb : Expr pqxdhOps Γ .bool) :
    Expr pqxdhOps Γ authM5StateTy :=
  .pair (emptyAuthHybridStE secb) (.pair .nil .nil)

@[expose] def dummyMsgKeysE {Γ : List PT} : Expr pqxdhOps Γ msgKeysTy :=
  .pair (litB 32 []) (.pair (litB 32 []) (litB 16 []))

/-- Additional `IdealAuthSession` projections (`ad`, `aeadCt`, `msgPlain`, `ck1_0`) matching
    `idealAuthSessionTy` in `AuthPrfBase.lean`. -/
@[expose] def iasAd {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B 8318) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))))

@[expose] def iasAeadCt {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxWireLen) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))))

@[expose] def iasMsgPlain {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxMsgLen) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))))))

@[expose] def iasMsgPlainWire {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxWireLen) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB authMaxMsgLen 4096 (iasMsgPlain s)

@[expose] def bKeyEq {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) : Expr pqxdhOps Γ .bool :=
  eLet (.pair a b) fun ab =>
  eCaseSum (.fst (v ab))
    (fun l1 => eCaseSum (.snd (v ab))
      (fun l2 => .and (sidEq (.fst (v l1)) (.fst (v l2))) (bytesBeq 32 (.snd (v l1)) (.snd (v l2))))
      (fun _ => .bool false))
    (fun r1 => eCaseSum (.snd (v ab))
      (fun _ => .bool false)
      (fun r2 => .and (bytesBeq 32 (.fst (v r1)) (.fst (v r2))) (bytesBeq 32 (.snd (v r1)) (.snd (v r2)))))

@[expose] def mkKeyEq {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) : Expr pqxdhOps Γ .bool :=
  .and (bKeyEq (.fst a) (.fst b)) (bytesBeq 32 (.snd a) (.snd b))

@[expose] def isTargetB2RootKeyE {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32)) : Expr pqxdhOps Γ .bool :=
  eLet (.pair tk? rk) fun p =>
  eCaseOpt (.fst (v p)) (.bool false) fun tk =>
    eCaseSum (v tk) (fun _ => .bool false) (fun r => bytesBeq 32 (.fst (v r)) (.snd (v p)))

/-! ## Section 2: Atomic Shadow State, `roQuery`/`roRootQuery` Arms, and Shadow Sync -/

@[reducible, expose] def authM5AtomicTy : Ty pqAtomicSig := embedTy authM5StateTy
@[reducible, expose] def authM5ShadowStTy : Ty pqAtomicSig := .prod authM5AtomicTy roBothAvlTy

@[expose] def forgetAuthM5Shadow (s : authM5ShadowStTy.denote) : authM5AtomicTy.denote := s.1

@[expose] def m5RoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) : Expr pqAtomicOps Γ roListAtomicTy :=
  liftExpr1 (asRoCache (m5Base (Γ := [authM5StateTy]) (.var .zero))) mstE

@[expose] def m5RootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) : Expr pqAtomicOps Γ roRootListAtomicTy :=
  liftExpr1 (asRootRoCache (m5Base (Γ := [authM5StateTy]) (.var .zero))) mstE

@[expose] def m5HasWonE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) : Expr pqAtomicOps Γ .bool :=
  liftExpr1 (asHasWonAuth (m5Base (Γ := [authM5StateTy]) (.var .zero))) mstE

@[expose] def m5SetRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (roE : Expr pqAtomicOps Γ roListAtomicTy) : Expr pqAtomicOps Γ authM5AtomicTy :=
  liftExpr2
    (m5SetBase (Γ := [roCacheLegTy, authM5StateTy]) (.var (.succ .zero))
      (stUpd (m5Base (.var (.succ .zero))) (ro := .var .zero)))
    roE mstE

@[expose] def m5SetRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) : Expr pqAtomicOps Γ authM5AtomicTy :=
  liftExpr2
    (m5SetBase (Γ := [rootRoCacheLegTy, authM5StateTy]) (.var (.succ .zero))
      (stUpd (m5Base (.var (.succ .zero))) (root := .var .zero)))
    rootE mstE

/-- `O(log cap)` `.roQuery` arm on `authM5ShadowStTy`, optionally short-circuiting on `hasWonAuth`. -/
@[expose] def roM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    Comp pqAtomicOps A.toIface Γ (.prod authRespAtomicTy authM5ShadowStTy) :=
  .bind (.ret (.pair msE secE))
    (if checkAuth then
      .ite (m5HasWonE (.fst (.fst .v0)))
        (.ret (.pair aNoneAtomicE (.fst .v0)))
        (.bind (roShadowStepC A cap
            (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
          (.ret (.pair (aDrKeyAtomicE (.fst .v0))
            (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
              (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))
     else
      .bind (roShadowStepC A cap
          (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aDrKeyAtomicE (.fst .v0))
          (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))

/-- `O(log cap)` `.roRootQuery` arm on `authM5ShadowStTy`, optionally short-circuiting on `hasWonAuth`. -/
@[expose] def roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    Comp pqAtomicOps A.toIface Γ (.prod authRespAtomicTy authM5ShadowStTy) :=
  .bind (.ret (.pair msE inpE))
    (if checkAuth then
      .ite (m5HasWonE (.fst (.fst .v0)))
        (.ret (.pair aNoneAtomicE (.fst .v0)))
        (.bind (roRootShadowStepC A cap
            (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
          (.ret (.pair (aRootKdfAtomicE (.fst .v0))
            (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
              (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))
     else
      .bind (roRootShadowStepC A cap
          (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aRootKdfAtomicE (.fst .v0))
          (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))

/-- Pure `O(log cap)` post-step sync of `roBothAvlTy` on `(authRespAtomicTy × authM5AtomicTy)`. -/
@[expose] def syncM5ShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps I Γ (.prod authRespAtomicTy authM5ShadowStTy) :=
  .bind (.ret (.pair rsmE roBothE))
    (.bind (syncRoBothC cap
        (m5RoCacheE (.snd (.fst .v0)))
        (m5RootRoCacheE (.snd (.fst .v0)))
        (.snd .v0))
      (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))

/-- Lift any single-argument `pqxdhOps` computation through a `TagLift`. -/
@[expose] def liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    Comp pqAtomicOps A.toIface Γ (embedTy r) :=
  .bind (.ret e)
    (compRename (Γ := [embedTy a]) (Δ := embedTy a :: Γ) (fun | .zero => .zero) (mapComp tl c))

/-- Lift a single-argument `pqPrimIface` computation into a `pqChalIface C` atomic target. -/
@[expose] def liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    Comp pqAtomicOps A.toIface Γ (embedTy r) :=
  liftM5Comp1 tl (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) e

/-! ## Section 3: Shared Clamped One-Key M5 Other-Query Handlers (`pqxdhOps`) -/

section M5OtherHandlers

variable (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}

@[expose] def m5InitPrin1KeyB (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) body
   else id) <|
  .ite (eAny K (asPrincipals (v st)) fun e => natEq (.fst (v e)) (v u))
    (.ret (.pair aNone (v mst))) <|
  bindV (samplePrim .bytes32) fun s0 =>
  bindV (queryPrim .x25519Base (v s0)) fun ik =>
  .ret (.pair (aInitPrin (v ik) (v ik))
    (m5SetBase (v mst) (stUpd (v st) (prin := .cons
      (.pair (v u) (peMk (v s0) (v ik) (v s0) (v ik) (.bool false))) (asPrincipals (v st))))))

@[expose] def m5CorruptB (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) body
   else id) <|
  caseOptV (eFind K (asPrincipals (v st)) fun e => natEq (.fst (v e)) (v u))
    (.ret (.pair aNone (v mst))) fun e =>
  .ret (.pair (aCorr (peSecIKA0 (.snd (v e))) (peSecIKAsign (.snd (v e))))
    (m5SetBase (v mst) (stUpd (v st) (prin := eMap K (asPrincipals (v st)) fun x =>
      .ite (natEq (.fst (v x)) (v u))
        (.pair (.fst (v x)) (peUpd (.snd (v x)) (corrupted := .bool true))) (v x)))))

@[expose] def m5GenSpkB (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) body
   else id) <|
  .ite (eAny K (asSpkBundles (v st)) fun e => nat2Eq (.fst (v e)) (v x))
    (.ret (.pair aNone (v mst))) <|
  caseOptV (eFind K (asPrincipals (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (.pair aNone (v mst))) fun uE =>
  bindV (samplePrim .bytes32) fun spkSk =>
  bindV (queryPrim .x25519Base (v spkSk)) fun spkPk =>
  bindV (samplePrim .random64) fun r1 =>
  bindV (queryPrim (.sigSign 33)
    (.pair (peSecIKAsign (.snd (v uE))) (.pair (encEC (v spkPk)) (v r1)))) fun sig1 =>
  bindV (samplePrim .random64) fun seed =>
  bindV (queryPrim .kemKeyGen (v seed)) fun kp =>
  bindV (samplePrim .random64) fun r2 =>
  bindV (queryPrim (.sigSign 1569) (.pair (peSecIKAsign (.snd (v uE)))
    (.pair (encKEM (.fst (v kp))) (v r2)))) fun sig2 =>
  .ret (.pair
    (aBundle (buMk (peIkAPk (.snd (v uE))) (u32OfNat (.snd (v x))) (v spkPk) (v sig1) .none
      (u32OfNat (.snd (v x))) (.fst (v kp)) (v sig2)))
    (m5SetBase (v mst) (stUpd (v st) (spks := .cons (.pair (v x)
      (sbMk (v spkSk) (v spkPk) (v sig1) (.snd (v kp)) (.fst (v kp)) (v sig2) (.bool false)))
      (asSpkBundles (v st))))))

@[expose] def m5GenOpkB (mst : Var Γ₁ authM5StateTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) body
   else id) <|
  .ite (eAny K (asOpkEntries (v st)) fun e => nat3Eq (.fst (v e)) (v x))
    (.ret (.pair aNone (v mst))) <|
  bindV (samplePrim .bytes32) fun sk =>
  bindV (queryPrim .x25519Base (v sk)) fun pk =>
  .ret (.pair (aPk (v pk))
    (m5SetBase (v mst) (stUpd (v st) (opks := .cons
      (.pair (v x) (oeMk (v sk) (v pk) (.bool false))) (asOpkEntries (v st))))))

@[expose] def m5RegisterB (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV (m5Base (v mst)) fun st =>
  (if checkAuth then fun body => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) body
   else id) <|
  .ite (.not (natEq (bytesLen 32 (v sk)) (.nat 32))) (.ret (.pair aNone (v mst))) <|
  bindV (queryPrim .x25519Base (v sk)) fun pk =>
  bindV (queryPrim .pow8 (v pk)) fun p8 =>
  .ret (.pair (aPk (v pk))
    (m5SetBase (v mst) (stUpd (v st) (adv := .cons (.pair (v p8) (v pk)) (asAdvKeys (v st))))))

end M5OtherHandlers

/-! ## Section 4: Shared M5 `prepareAuthM5SendKC`, `finishAuthM5SendNoPE`, and Send Tails -/

abbrev m5SendFlagsTy : PT := .prod .bool (.prod .bool (.prod .bool (.prod .bool .bool)))
abbrev m5SendKeys7Ty : PT :=
  .prod (B 32) (.prod (B 32) (.prod (B 32) (.prod (B 1568)
    (.prod (B 32) (.prod (B 32) (B 32))))))
abbrev m5SendCachesTy : PT := .prod roCacheLegTy rootRoCacheLegTy

abbrev preparedM5SendTy : PT :=
  .prod sessionIdTy
    (.prod principalEntryTy
      (.prod (.opt (.prod .nat principalEntryTy))
        (.prod m5SendFlagsTy
          (.prod preKeyBundleTy
            (.prod (.prod (B authMaxMsgLen) (B authMaxMsgLen))
              (.prod m5SendKeys7Ty
                (.prod drKeyTy
                  (.prod (.prod (B 32) (B 32))
                    (.prod (B authMaxMsgLen) m5SendCachesTy)))))))))

@[expose, simp] def preparedM5SendToVal {S : Setup} (p : PreparedAuthM5Send S) :
    preparedM5SendTy.denote :=
  (sessionIdToVal p.sid,
    (principalEntryToVal p.uEntry,
      (p.peerPrincipal?.map (Prod.map id principalEntryToVal),
        ((p.isFreshPeer, (p.isIdealSend, (p.spkHon, (p.opkHon, p.pqspkHon)))),
          (preKeyBundleToVal p.bundle,
            ((p.m0, p.m1),
              ((p.ekASk, (p.ekAPk, (p.ss, (p.kemCt, (p.ephASk, (p.ephAPk, p.spqrCoins)))))),
                (drKeyToVal p.drKey,
                  ((p.rk1, p.ck1_0),
                    (p.msgPlain,
                      (p.roCache'.map (Prod.map id drKeyToVal), p.rootRoCache')))))))))))

@[expose, reducible] def pmsSid {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ sessionIdTy := .fst p
@[expose, reducible] def pmsUEntry {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ principalEntryTy := .fst (.snd p)
@[expose, reducible] def pmsPeer? {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (.opt (.prod .nat principalEntryTy)) := .fst (.snd (.snd p))
@[expose, reducible] def pmsFlags {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ m5SendFlagsTy := .fst (.snd (.snd (.snd p)))
@[expose, reducible] def pmsIsFresh {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ .bool := .fst (pmsFlags p)
@[expose, reducible] def pmsIsIdeal {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ .bool := .fst (.snd (pmsFlags p))
@[expose, reducible] def pmsSpkHon {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ .bool := .fst (.snd (.snd (pmsFlags p)))
@[expose, reducible] def pmsOpkHon {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ .bool := .fst (.snd (.snd (.snd (pmsFlags p))))
@[expose, reducible] def pmsPqspkHon {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ .bool := .snd (.snd (.snd (.snd (pmsFlags p))))
@[expose, reducible] def pmsBundle {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ preKeyBundleTy := .fst (.snd (.snd (.snd (.snd p))))
@[expose, reducible] def pmsM01 {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (.prod (B authMaxMsgLen) (B authMaxMsgLen)) :=
  .fst (.snd (.snd (.snd (.snd (.snd p)))))
@[expose, reducible] def pmsKeys7 {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ m5SendKeys7Ty := .fst (.snd (.snd (.snd (.snd (.snd (.snd p))))))
@[expose, reducible] def pmsEkASk {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (pmsKeys7 p)
@[expose, reducible] def pmsEkAPk {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (pmsKeys7 p))
@[expose, reducible] def pmsSs {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (.snd (pmsKeys7 p)))
@[expose, reducible] def pmsKemCt {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 1568) := .fst (.snd (.snd (.snd (pmsKeys7 p))))
@[expose, reducible] def pmsEphASk {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (.snd (.snd (.snd (pmsKeys7 p)))))
@[expose, reducible] def pmsEphAPk {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (pmsKeys7 p))))))
@[expose, reducible] def pmsSpqrCoins {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .snd (.snd (.snd (.snd (.snd (.snd (pmsKeys7 p))))))
@[expose, reducible] def pmsDrKey {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ drKeyTy := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd p)))))))
@[expose, reducible] def pmsRkCk {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (.prod (B 32) (B 32)) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p))))))))
@[expose, reducible] def pmsRk1 {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .fst (pmsRkCk p)
@[expose, reducible] def pmsCk1_0 {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B 32) := .snd (pmsRkCk p)
@[expose, reducible] def pmsMsgPlain {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ (B authMaxMsgLen) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p)))))))))
@[expose, reducible] def pmsCaches {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ m5SendCachesTy :=
  .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p)))))))))
@[expose, reducible] def pmsRoCache {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ roCacheLegTy := .fst (pmsCaches p)
@[expose, reducible] def pmsRootRoCache {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ rootRoCacheLegTy := .snd (pmsCaches p)

/-- Persists `(p.roCache', p.rootRoCache')` into `mst` on rejected `spqrInitSend`. -/
@[expose] def m5PersistPreparedSendE {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) :
    Expr pqxdhOps Γ authM5StateTy :=
  eLet (.pair mst p) fun mp =>
    m5SetBase (.fst (v mp))
      (stUpd (m5Base (.fst (v mp)))
        (ro := pmsRoCache (.snd (v mp))) (root := pmsRootRoCache (.snd (v mp))))

/-- Pure `Expr` translation of `finishAuthM5SendNoP` given prepared send `p` and completion fields. -/
@[expose] def finishAuthM5SendNoPE {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) :
    Expr pqxdhOps Γ RSM5 :=
  eLet (.pair p (.pair mst (.pair mkSeed (.pair ck1_1 (.pair spqrSalt?
      (.pair pqMsg (.pair mk (.pair ad (.pair aeadCt msgPlain))))))))) fun args =>
  eLet (.fst (v args)) fun p =>
  eLet (.fst (.snd (v args))) fun m =>
  eLet (.fst (.snd (.snd (v args)))) fun msV =>
  eLet (.fst (.snd (.snd (.snd (v args))))) fun c1V =>
  eLet (.fst (.snd (.snd (.snd (.snd (v args)))))) fun saltV =>
  eLet (.fst (.snd (.snd (.snd (.snd (.snd (v args))))))) fun pqV =>
  eLet (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))) fun mkV =>
  eLet (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))) fun adV =>
  eLet (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))))) fun ctV =>
  eLet (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))))) fun mpV =>
  eLet (m5Hyb (v m)) fun hst =>
  eLet (ahsBase (v hst)) fun st =>
  eLet (pmsUEntry (v p)) fun uE =>
  eLet (pmsPeer? (v p)) fun pp =>
  eLet (pmsBundle (v p)) fun bu =>
  eLet (pmsM01 (v p)) fun m01 =>
  eLet (pmsDrKey (v p)) fun dk =>
  eLet (hdMk (peIkAPk (v uE)) (pmsEkAPk (v p)) (pkbSpkId (v bu)) (optFst (pkbOpkB? (v bu)))
    (pkbPqspkId (v bu)) (pmsKemCt (v p))) fun hdr =>
  eLet (pmMk (v hdr) (pmsEphAPk (v p)) (v pqV) (v ctV)) fun wm =>
  eLet (seMk (pmsSid (v p)) (pkbIkB (v bu)) (pkbSpkB (v bu)) (optSnd (pkbOpkB? (v bu)))
    (pkbPqspkB (v bu)) (pmsSpkHon (v p)) (pmsOpkHon (v p)) (pmsPqspkHon (v p))
    (pmsEkASk (v p)) (pmsEphASk (v p)) (pmsIsFresh (v p))
    (.and (pmsIsFresh (v p)) (.not (bytesBeq authMaxMsgLen (.fst (v m01)) (.snd (v m01)))))) fun se =>
  eLet (eCaseOpt (v pp) (.pair (asSentOPKEvents (v st)) (asSentNoOPKEvents (v st))) fun pP =>
    eCaseOpt (pkbOpkB? (v bu))
      (.pair (asSentOPKEvents (v st))
        (.cons (snoMk (peIkAPk (v uE)) (peIkAPk (.snd (v pP))) (pkbSpkB (v bu))
          (pmsEkAPk (v p)) (pkbPqspkB (v bu)) (pmsKemCt (v p)) (v mpV) (.bool false))
          (asSentNoOPKEvents (v st))))
      fun oP =>
        .pair
          (.cons (soMk (peIkAPk (v uE)) (peIkAPk (.snd (v pP))) (pkbSpkB (v bu))
            (.snd (v oP)) (pmsEkAPk (v p)) (pkbPqspkB (v bu)) (pmsKemCt (v p)) (v mpV) (.bool false))
            (asSentOPKEvents (v st)))
          (asSentNoOPKEvents (v st))) fun sentEvs =>
  eLet (ikrMk (pmsSid (v p)) (pkbPqspkB (v bu)) (pmsKemCt (v p)) (pmsSs (v p))) fun initRec =>
  eLet (.ite (pmsIsIdeal (v p))
    (.cons (iasMk (pmsSid (v p)) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
      (optSnd (pkbOpkB? (v bu))) (pmsEkAPk (v p)) (pkbPqspkB (v bu)) (pmsKemCt (v p))
      (pmsEphAPk (v p)) (v saltV) (v pqV) (v adV) (v ctV) (v mpV) (v dk)
      (pmsRk1 (v p)) (pmsCk1_0 (v p)) (v msV) (v c1V) (v mkV)) (ahsIdealSessions (v hst)))
    (ahsIdealSessions (v hst))) fun idealS' =>
  eLet (m5Upd (v m) (hyb := ahsUpd (v hst)
    (base := stUpd (v st)
      (sess := .cons (v se) (asSessions (v st)))
      (usedS := .cons (pmsSid (v p)) (asUsedSendSessions (v st)))
      (sOE := .fst (v sentEvs)) (sNE := .snd (v sentEvs))
      (ro := pmsRoCache (v p)) (root := pmsRootRoCache (v p)))
    (initR := .cons (v initRec) (ahsInitKemRecs (v hst)))
    (idealS := v idealS'))) fun mst' =>
  .pair (.ite (isSomeE (v pp)) (aSendFresh (v wm))
      (aSendUnfresh (v dk) (pmsRk1 (v p)) (v c1V) (v wm)))
    (v mst')

/-- Clamped `pqxdhOps` translation of `prepareAuthM5SendPrim checkAuth idealFreshAead`. -/
@[expose] def prepareAuthM5SendKC (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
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
  letV (if opk then (.inl (.pair (v u) (v i)) : Expr pqxdhOps _ sessionIdTy)
        else .inr (.inl (.pair (v u) (v i)))) fun sid =>
  .ite (.not (natEq (bytesLen authMaxMsgLen (v m0)) (bytesLen authMaxMsgLen (v m1)))) (.ret .none) <|
  .ite (eAny K_on (asUsedSendSessions (v st)) fun e => sidEq (v e) (v sid)) (.ret .none) <|
  caseOptV (eFind K_on (asPrincipals (v st)) fun e => natEq (.fst (v e)) (v u)) (.ret .none) fun uPair =>
  letV (.snd (v uPair)) fun uE =>
  bindV (findHonestC S K_on st (pkbIkB (v bu))) fun pp =>
  letV (eCaseOpt (v pp) (.bool false) fun pP => .not (peCorrupted (.snd (v pP)))) fun isFresh =>
  .ite (.and (.not (v isFresh)) (.not (bytesBeq authMaxMsgLen (v m0) (v m1)))) (.ret .none) <|
  letV (.ite (v isFresh)
      (.ite (v idAead) (v m0) (.ite (asSecb (v st)) (v m1) (v m0)))
      (v m0)) fun msgPlain =>
  bindV (koskBundleOkC S K_on st bu) fun koskOk =>
  .ite (.not (v koskOk)) (.ret .none) <|
  bindV (samplePrim .bytes32) fun ekASk =>
  bindV (samplePrim .bytes32) fun kemCoins =>
  bindV (samplePrim .bytes32) fun ephASk =>
  bindV (samplePrim .bytes32) fun spqrCoins =>
  bindV (resolveSigPkC S K_on st (pkbIkB (v bu))) fun sigPkB =>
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
  bindV (checkBundleProvenanceExactC S K_on st bu) fun prov =>
  bindV (checkBundleSpkHonIdealC S K_on st bu) fun spkHonIdeal =>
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

/-- `pqxdhOps` translation of `finishNonIdealSendPrim` (5 primitive queries). -/
@[expose] def finishNonIdealSendKC {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSM5 :=
  bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun mkSeed =>
  bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun ck1_1 =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?) (.ret (.pair aNone (m5PersistPreparedSendE (v mst) (v p)))) fun sp =>
  letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
    (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (.fst (.snd (v sp))))) fun mk =>
  bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
    (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct =>
  .ret (finishAuthM5SendNoPE (v p) (v mkSeed) (v ck1_1) (.fst (.snd (v sp)))
    (.snd (.snd (v sp))) (v mk) (v ad) (v ct) (pmsMsgPlain (v p)) (v mst))

/-- `pqxdhOps` translation of `finishUnifSendPrim` (returns `((resp, mst'), nonB2')`). -/
@[expose] def finishUnifSendKC {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSM5 (.list (B 32))) :=
  letV (.ite (pmsIsIdeal (v p)) (v nonB2) (.cons (.fst (pmsDrKey (v p))) (v nonB2))) fun nonB2' =>
  bindV (.ite (pmsIsIdeal (v p))
      (bindV (samplePrim .bytes32) fun ms =>
       bindV (samplePrim .bytes32) fun cn => .ret (.pair (v ms) (v cn)))
      (bindV (queryPrim .chainKdfSeed (pmsCk1_0 (v p))) fun ms =>
       bindV (queryPrim .chainKdfNext (pmsCk1_0 (v p))) fun cn => .ret (.pair (v ms) (v cn)))) fun ckP =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen)
    (.pair (.snd (.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p)))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair (.pair aNone (m5PersistPreparedSendE (v mst) (v p))) (v nonB2'))) fun sp =>
  letV (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
    (pmsEphAPk (v p)) (.snd (.snd (v sp)))) fun ad =>
  .ite (pmsIsIdeal (v p))
    (bindV (samplePrim .msgKeys80) fun mk =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen 8184)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct0 =>
     bindV (samplePrim .bytes32) fun t =>
     letV (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB 8184 8
         (Expr.op (O := pqxdhOps) (Sum.inl (.take 8184))
           (.pair (.sub (bytesLen 8184 (v ct0)) (.nat 8)) (v ct0)))
         (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB 32 8 (v t))) fun aeadCt =>
     .ret (.pair (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v aeadCt)
       (pmsMsgPlain (v p)) (v mst)) (v nonB2')))
    (bindV (queryPrim (.deriveMsgKeys 32) (.pair (.fst (v ckP)) (.fst (.snd (v sp))))) fun mk =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
       (.pair (v mk) (.pair (v ad) (pmsMsgPlain (v p))))) fun ct =>
     .ret (.pair (finishAuthM5SendNoPE (v p) (.fst (v ckP)) (.snd (v ckP))
       (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v mk) (v ad) (v ct)
       (pmsMsgPlain (v p)) (v mst)) (v nonB2')))

/-! ## Section 5: Shared M5 `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`, and Recv Helpers -/

abbrev m5RecvSchedOptTy : PT := .opt (.prod drKeyTy (.prod (B 32) (.prod (B 32) (B authMaxWireLen))))
abbrev m5RecvSchedResTy : PT :=
  .prod m5RecvSchedOptTy
    (.prod roCacheLegTy (.prod rootRoCacheLegTy (.prod idealRootCacheTy m5MkSaltCacheTy)))

abbrev preparedM5RecvTy : PT :=
  .prod principalEntryTy
    (.prod spkBundleEntryTy
      (.prod (.opt (B 32))
        (.prod (B 192)
          (.prod (B 32)
            (.prod (B 8318)
              (.prod preKeyMsgTy
                (.prod .bool
                  (.prod (.opt idealAuthSessionTy)
                    (.prod .bool
                      (.prod authHybridStateTy recvFinishTagTy))))))))))

@[expose, simp] def m5RecvTagToVal {S : Setup} : AuthM5RecvTag S → recvFinishTagTy.denote
  | .opk k j o kE bE oE ut msg hstDec =>
    .inl ((k.val, (j.val, o.val)),
      (principalEntryToVal kE, (spkBundleEntryToVal bE, (opkEntryToVal oE,
        (ut.map (fun (k, p, s, e) => (k, (p, (s, e)))),
          (preKeyMsgToVal msg, authHybridStateToVal hstDec))))))
  | .noOpk k j l kE bE ut msg hstDec =>
    .inr ((k.val, (j.val, l.val)),
      (principalEntryToVal kE, (spkBundleEntryToVal bE,
        (ut.map (fun (k, p, s, e) => (k, (p, (s, e)))),
          (preKeyMsgToVal msg, authHybridStateToVal hstDec)))))

@[expose, simp] def preparedM5RecvToVal {S : Setup} (p : PreparedAuthM5Recv S) :
    preparedM5RecvTy.denote :=
  (principalEntryToVal p.kEntry,
    (spkBundleEntryToVal p.bEntry,
      (p.opkPk?,
        (p.secrets,
          (p.dhRatchet,
            (p.ad,
              (preKeyMsgToVal p.msg,
                (p.isUncorruptedHonestSender,
                  (p.matchedSess?.map idealAuthSessionToVal,
                    (p.sameEph,
                      (authHybridStateToVal p.hstDec, m5RecvTagToVal p.tag)))))))))))

@[expose, simp] def m5RecvSchedResToVal {S : Setup} (r : AuthM5RecvScheduleRes S) :
    m5RecvSchedResTy.denote :=
  (r.1.map (fun (dk, rk, ck, pt) => (drKeyToVal dk, (rk, (ck, pt)))),
    (r.2.1.map (Prod.map id drKeyToVal),
      (r.2.2.1,
        (idealRootCacheToVal r.2.2.2.1, m5MkSaltCacheToVal r.2.2.2.2))))

@[expose, reducible] def pmrKEntry {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ principalEntryTy := .fst p
@[expose, reducible] def pmrBEntry {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ spkBundleEntryTy := .fst (.snd p)
@[expose, reducible] def pmrSecrets {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ (B 192) := .fst (.snd (.snd (.snd p)))
@[expose, reducible] def pmrDhR {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ (B 32) := .fst (.snd (.snd (.snd (.snd p))))
@[expose, reducible] def pmrAd {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ (B 8318) := .fst (.snd (.snd (.snd (.snd (.snd p)))))
@[expose, reducible] def pmrMsg {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ preKeyMsgTy := .fst (.snd (.snd (.snd (.snd (.snd (.snd p))))))
@[expose, reducible] def pmrIsUncorr {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ .bool := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd p)))))))
@[expose, reducible] def pmrMatched? {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ (.opt idealAuthSessionTy) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p))))))))
@[expose, reducible] def pmrSameEph {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ .bool :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p)))))))))
@[expose, reducible] def pmrHstDec {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ authHybridStateTy :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p))))))))))
@[expose, reducible] def pmrTag {Γ : List PT} (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    Expr pqxdhOps Γ recvFinishTagTy :=
  .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd p))))))))))

/-- Clamped `pqxdhOps` translation of `prepareAuthM5RecvOPKPrim` / `prepareAuthM5RecvNoOPKPrim`. -/
@[expose] def prepareAuthM5RecvKC (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5RecvTy) :=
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
    bindV (findMV (min K_on S.N_dh) (ahsIdealSessions (v hstDec)) fun s =>
        matchIdealAuthHandshakeC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun matched? =>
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
    bindV (findMV (min K_on S.N_dh) (ahsIdealSessions (v hstDec)) fun s =>
        matchIdealAuthHandshakeC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun matched? =>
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

/-- Clamped `pqxdhOps` translation of `AuthM5RecvTag.finishPrim checkAuth` (persists RO/IRC/MKC
    caches on reject before returning `.noneResp`). -/
@[expose] def finishAuthM5RecvKC (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    Comp pqxdhOps pqPrimIface Δ RSM5 :=
  letV schedRes fun sr =>
  letV (.fst (v sr)) fun res? =>
  letV (.fst (.snd (v sr))) fun roC =>
  letV (.fst (.snd (.snd (v sr)))) fun rootC =>
  letV (.fst (.snd (.snd (.snd (v sr))))) fun irc =>
  letV (.snd (.snd (.snd (.snd (v sr))))) fun mkc =>
  caseSumV (v tag)
    (fun opkT =>
      letV (.fst (v opkT)) fun kjo =>
      letV (.fst (.snd (v opkT))) fun kE =>
      letV (.fst (.snd (.snd (v opkT)))) fun bE =>
      letV (.fst (.snd (.snd (.snd (v opkT))))) fun oE =>
      letV (.fst (.snd (.snd (.snd (.snd (v opkT)))))) fun usedT =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (v opkT))))))) fun msg =>
      letV (.snd (.snd (.snd (.snd (.snd (.snd (v opkT))))))) fun hstDec =>
      letV (ahsBase (v hstDec)) fun st =>
      caseOptV (v res?)
        (.ret (.pair aNone (.pair (ahsUpd (v hstDec)
            (base := stUpd (v st) (ro := v roC) (root := v rootC)))
          (.pair (v irc) (v mkc)))))
        fun res =>
      letV (.fst (v res)) fun drKey =>
      letV (.fst (.snd (v res))) fun rk1 =>
      letV (.fst (.snd (.snd (v res)))) fun ck11 =>
      letV (.snd (.snd (.snd (v res)))) fun pt =>
      letV (eMap K_on (asOpkEntries (v st)) fun e =>
        .ite (nat3Eq (.fst (v e)) (v kjo))
          (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .bool true))) (v e)) fun opks' =>
      bindV (findHonestC S K_on st (hdrIkAPk (pkmHdr (v msg)))) fun snd? =>
      caseOptV (v snd?)
        (.ret (.pair (aRecvUnfresh (v drKey) (v rk1) (v ck11) (v pt))
          (.pair (ahsUpd (v hstDec) (base := stUpd (v st) (opks := v opks')
            (usedO := .cons (v kjo) (asUsedRecvOPK (v st)))
            (kyb := v usedT) (ro := v roC) (root := v rootC)))
            (.pair (v irc) (v mkc)))))
        fun sndP =>
          .ite (.not (peCorrupted (.snd (v sndP))))
            (letV (roMk (peCorrupted (v kE)) (hdrIkAPk (pkmHdr (v msg))) (peIkAPk (v kE))
                (sbSpkPk (v bE)) (oeOpkPk (v oE)) (hdrEkAPk (pkmHdr (v msg)))
                (sbPqspkPk (v bE)) (hdrKemCt (pkmHdr (v msg))) (v pt)) fun recvEv =>
             bindV (consumeFirstMV (min K_on S.N_dh) (asSentOPKEvents (v st))
               (fun s => matchSentOPKC recvEv s) (fun s => soMarkMatched (v s))) fun mOut =>
             letV (if checkAuth then boolOr (asHasWonAuth (v st)) (.not (.fst (v mOut)))
                   else asHasWonAuth (v st)) fun won' =>
             .ret (.pair aRecvHonest (.pair (ahsUpd (v hstDec) (base := stUpd (v st)
               (hasWon := v won') (opks := v opks')
               (usedO := .cons (v kjo) (asUsedRecvOPK (v st)))
               (kyb := v usedT) (sOE := .snd (v mOut))
               (rOE := .cons (v recvEv) (asRecvdOPKEvents (v st)))
               (ro := v roC) (root := v rootC)))
               (.pair (v irc) (v mkc)))))
            (.ret (.pair aRecvHonest (.pair (ahsUpd (v hstDec) (base := stUpd (v st)
              (opks := v opks') (usedO := .cons (v kjo) (asUsedRecvOPK (v st)))
              (kyb := v usedT) (ro := v roC) (root := v rootC)))
              (.pair (v irc) (v mkc))))))
    (fun noOpkT =>
      letV (.fst (v noOpkT)) fun kjl =>
      letV (.fst (.snd (v noOpkT))) fun kE =>
      letV (.fst (.snd (.snd (v noOpkT)))) fun bE =>
      letV (.fst (.snd (.snd (.snd (v noOpkT))))) fun usedT =>
      letV (.fst (.snd (.snd (.snd (.snd (v noOpkT)))))) fun msg =>
      letV (.snd (.snd (.snd (.snd (.snd (v noOpkT)))))) fun hstDec =>
      letV (ahsBase (v hstDec)) fun st =>
      caseOptV (v res?)
        (.ret (.pair aNone (.pair (ahsUpd (v hstDec)
            (base := stUpd (v st) (ro := v roC) (root := v rootC)))
          (.pair (v irc) (v mkc)))))
        fun res =>
      letV (.fst (v res)) fun drKey =>
      letV (.fst (.snd (v res))) fun rk1 =>
      letV (.fst (.snd (.snd (v res)))) fun ck11 =>
      letV (.snd (.snd (.snd (v res)))) fun pt =>
      bindV (findHonestC S K_on st (hdrIkAPk (pkmHdr (v msg)))) fun snd? =>
      caseOptV (v snd?)
        (.ret (.pair (aRecvUnfresh (v drKey) (v rk1) (v ck11) (v pt))
          (.pair (ahsUpd (v hstDec) (base := stUpd (v st)
            (usedN := .cons (v kjl) (asUsedRecvNoOPK (v st)))
            (kyb := v usedT) (ro := v roC) (root := v rootC)))
            (.pair (v irc) (v mkc)))))
        fun sndP =>
          .ite (.not (peCorrupted (.snd (v sndP))))
            (letV (rnoMk (peCorrupted (v kE)) (hdrIkAPk (pkmHdr (v msg))) (peIkAPk (v kE))
                (sbSpkPk (v bE)) (hdrEkAPk (pkmHdr (v msg)))
                (sbPqspkPk (v bE)) (hdrKemCt (pkmHdr (v msg))) (v pt)) fun recvEv =>
             bindV (consumeFirstMV (min K_on S.N_dh) (asSentNoOPKEvents (v st))
               (fun s => matchSentNoOPKC recvEv s) (fun s => snoMarkMatched (v s))) fun mOut =>
             letV (if checkAuth then boolOr (asHasWonAuth (v st)) (.not (.fst (v mOut)))
                   else asHasWonAuth (v st)) fun won' =>
             .ret (.pair aRecvHonest (.pair (ahsUpd (v hstDec) (base := stUpd (v st)
               (hasWon := v won')
               (usedN := .cons (v kjl) (asUsedRecvNoOPK (v st)))
               (kyb := v usedT) (sNE := .snd (v mOut))
               (rNE := .cons (v recvEv) (asRecvdNoOPKEvents (v st)))
               (ro := v roC) (root := v rootC)))
               (.pair (v irc) (v mkc)))))
            (.ret (.pair aRecvHonest (.pair (ahsUpd (v hstDec) (base := stUpd (v st)
              (usedN := .cons (v kjl) (asUsedRecvNoOPK (v st)))
              (kyb := v usedT) (ro := v roC) (root := v rootC)))
              (.pair (v irc) (v mkc))))))

/-! ## Section 6: Shared Cache Evaluators, Corrupted Tail, G3.7 Recv Schedule, and Finalize -/

/-- Clamped `pqxdhOps` translation of `evalIdealRootCache`. -/
@[expose] def evalIdealRootCacheKC (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy)
    (sid : Expr pqxdhOps Γ sessionIdTy) (dh : Expr pqxdhOps Γ (B 32)) :
    Comp pqxdhOps pqPrimIface Γ (.prod (.prod (B 32) (B 32)) idealRootCacheTy) :=
  letV (.pair irc (.pair sid dh)) fun args =>
  letV (.fst (v args)) fun c =>
  letV (.fst (.snd (v args))) fun s =>
  letV (.snd (.snd (v args))) fun d =>
  caseOptV (eFind K_on (v c) fun e =>
      .and (sidEq (.fst (.fst (v e))) (v s)) (bytesBeq 32 (.snd (.fst (v e))) (v d)))
    (bindV (samplePrim .bytes32) fun r =>
     bindV (samplePrim .bytes32) fun ck =>
     .ret (.pair (.pair (v r) (v ck)) (.cons (.pair (.pair (v s) (v d)) (.pair (v r) (v ck))) (v c))))
    fun hit => .ret (.pair (.snd (v hit)) (v c))

/-- Clamped `pqxdhOps` translation of `evalMkSaltCache`. -/
@[expose] def evalMkSaltCacheKC (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy)
    (sid : Expr pqxdhOps Γ sessionIdTy) (effSalt : Expr pqxdhOps Γ (B 32)) :
    Comp pqxdhOps pqPrimIface Γ (.prod msgKeysTy m5MkSaltCacheTy) :=
  letV (.pair mkc (.pair sid effSalt)) fun args =>
  letV (.fst (v args)) fun c =>
  letV (.fst (.snd (v args))) fun s =>
  letV (.snd (.snd (v args))) fun salt =>
  caseOptV (eFind K_on (v c) fun e =>
      .and (sidEq (.fst (.fst (v e))) (v s)) (bytesBeq 32 (.snd (.fst (v e))) (v salt)))
    (bindV (samplePrim .msgKeys80) fun mk =>
     .ret (.pair (v mk) (.cons (.pair (.pair (v s) (v salt)) (v mk)) (v c))))
    fun hit => .ret (.pair (.snd (v hit)) (v c))

/-- `pqxdhOps` translation of `evalCorruptedTailMuPrim` (5 primitive queries). -/
@[expose] def evalCorruptedTailKC {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    Comp pqxdhOps pqPrimIface Γ m5RecvSchedOptTy :=
  letV (.pair drKey (.pair rk1 (.pair ck1_0 (.pair ad (.pair pqMsg aeadCt))))) fun args =>
  letV (.fst (v args)) fun dk =>
  letV (.fst (.snd (v args))) fun rk =>
  letV (.fst (.snd (.snd (v args)))) fun ck0 =>
  letV (.fst (.snd (.snd (.snd (v args))))) fun adV =>
  letV (.fst (.snd (.snd (.snd (.snd (v args)))))) fun pqV =>
  letV (.snd (.snd (.snd (.snd (.snd (v args)))))) fun ctV =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen) (.pair (.snd (.snd (v dk))) (v pqV))) fun sp? =>
  caseOptV (v sp?) (.ret .none) fun sp =>
  bindV (queryPrim .chainKdfSeed (v ck0)) fun mkSeed =>
  bindV (queryPrim .chainKdfNext (v ck0)) fun ck11 =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v sp)))) fun mk =>
  bindV (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
    (.pair (v mk) (.pair (v adV) (v ctV)))) fun pt? =>
  caseOptV (v pt?) (.ret .none) fun pt =>
  .ret (.some (.pair (v dk) (.pair (v rk) (.pair (v ck11) (v pt)))))

/-- `pqxdhOps` translation of `finishRecvScheduleG3_7TailPrim` (3 primitive queries). -/
@[expose] def finishRecvG3_7TailKC {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ roCacheLegTy) (rootC : Expr pqxdhOps Γ rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    Comp pqxdhOps pqPrimIface Γ m5RecvSchedResTy :=
  letV (.pair drKey (.pair rk1 (.pair mkSeed (.pair ck1_1 (.pair ad (.pair pqMsg
      (.pair aeadCt (.pair roC (.pair rootC (.pair irc mkc)))))))))) fun args =>
  letV (.fst (v args)) fun dk =>
  letV (.fst (.snd (v args))) fun rk =>
  letV (.fst (.snd (.snd (v args)))) fun ms =>
  letV (.fst (.snd (.snd (.snd (v args))))) fun c1 =>
  letV (.fst (.snd (.snd (.snd (.snd (v args)))))) fun adV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v args))))))) fun pqV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))) fun ctV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))) fun rcV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args)))))))))) fun rrcV =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))))) fun ircV =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v args))))))))))) fun mkcV =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen) (.pair (.snd (.snd (v dk))) (v pqV))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair .none (.pair (v rcV) (.pair (v rrcV) (.pair (v ircV) (v mkcV)))))) fun sp =>
  bindV (queryPrim (.deriveMsgKeys 32) (.pair (v ms) (.snd (v sp)))) fun mk =>
  bindV (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
    (.pair (v mk) (.pair (v adV) (v ctV)))) fun pt? =>
  caseOptV (v pt?)
    (.ret (.pair .none (.pair (v rcV) (.pair (v rrcV) (.pair (v ircV) (v mkcV)))))) fun pt =>
  .ret (.pair (.some (.pair (v dk) (.pair (v rk) (.pair (v c1) (v pt)))))
    (.pair (v rcV) (.pair (v rrcV) (.pair (v ircV) (v mkcV)))))

/-- Clamped `pqxdhOps` translation of `evalAuthM5RecvScheduleG3_7Prim`. -/
@[expose] def evalRecvScheduleG3_7KC (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ m5RecvSchedResTy :=
  letV (ahsBase (pmrHstDec (v p))) fun st =>
  caseOptV (pmrMatched? (v p))
    (bindV (hkdfRoC K_ro st (pmrSecrets (v p))) fun rDr =>
     bindV (rootRoC K_ro st (.fst (.fst (v rDr))) (pmrDhR (v p))) fun rRk =>
     bindV (queryPrim .chainKdfSeed (.snd (.fst (v rRk)))) fun ms =>
     bindV (queryPrim .chainKdfNext (.snd (.fst (v rRk)))) fun c1 =>
     finishRecvG3_7TailKC (.fst (v rDr)) (.fst (.fst (v rRk))) (v ms) (v c1)
       (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
       (.snd (v rDr)) (.snd (v rRk)) (m5Irc (v mst)) (m5Mkc (v mst)))
    fun s =>
      .ite (pmrSameEph (v p))
        (finishRecvG3_7TailKC (iasDrKey (v s)) (iasRk1 (v s)) (iasMkSeed (v s)) (iasCk1_1 (v s))
          (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
          (asRoCache (v st)) (asRootRoCache (v st)) (m5Irc (v mst)) (m5Mkc (v mst)))
        (bindV (evalIdealRootCacheKC K_on (m5Irc (v mst)) (iasSid (v s)) (pmrDhR (v p))) fun rIrc =>
         bindV (queryPrim .chainKdfSeed (.snd (.fst (v rIrc)))) fun ms =>
         bindV (queryPrim .chainKdfNext (.snd (.fst (v rIrc)))) fun c1 =>
         finishRecvG3_7TailKC (iasDrKey (v s)) (.fst (.fst (v rIrc))) (v ms) (v c1)
           (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
           (asRoCache (v st)) (asRootRoCache (v st)) (.snd (v rIrc)) (m5Mkc (v mst)))

/-- Clamped `pqxdhOps` translation of `finalizeAuthM5Prim S checkAuth secb b' mst`. -/
@[expose] def finalizeAuthM5BodyKC (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT} :
    Comp pqxdhOps pqPrimIface
      (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) .bool :=
  .ite
    (boolOr
      (boolOr
        (boolOr
          (hasDuplicateBytesDsl 32 (4 * min K_on S.N_dh) (.var .zero))
          (hasBadSigAuthDsl K_on (.var (.succ (.succ .zero)))))
        (hasKemPkCollisionAuthDsl K_on (.var (.succ (.succ .zero)))))
      (hasBadKemShCrRecordsDsl K_on (.var (.succ (.succ .zero)))))
    (samplePrim .bool)
    (if checkAuth then
      .ite (asHasWonAuth (.var (.succ .zero)))
        (.ret (.bool true))
        (.ite (notAllChallengedCleanDsl K_on (.var (.succ .zero)))
          (samplePrim .bool)
          (.ret (boolBeq
            (.var (.succ (.succ (.succ .zero))))
            (.var (.succ (.succ (.succ (.succ .zero))))))))
     else
      .ite (notAllChallengedCleanDsl K_on (.var (.succ .zero)))
        (samplePrim .bool)
        (.ret (boolBeq
          (.var (.succ (.succ (.succ .zero))))
          (.var (.succ (.succ (.succ (.succ .zero))))))))

/-- Clean stack wrapper for `finalizeAuthM5Prim S checkAuth secb b' mst` with exact stack
    `[authHybridStateTy, .bool, .bool]`. -/
@[expose] def finalizeAuthM5HybKC (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT} :
    Comp pqxdhOps pqPrimIface (authHybridStateTy :: .bool :: .bool :: Γ) .bool :=
  .bind (.ret (ahsBase (.var .zero)))
    (.bind (allHonestEcPksAuthDslK S K_on)
      (finalizeAuthM5BodyKC checkAuth S K_on))

/-- Closed 1-argument wrapper taking `(mst, (secb, b'))` for lifting via `liftM5Prim1`. -/
@[expose] def finalizeAuthM5ClosedKC (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy (.prod .bool .bool)] .bool :=
  .bind (.ret (.snd (.snd (.var .zero))))
    (.bind (.ret (.fst (.snd (.var (.succ .zero)))))
      (.bind (.ret (m5Hyb (.fst (.var (.succ (.succ .zero))))))
        (finalizeAuthM5HybKC checkAuth S K_on)))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase
