/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import VCVio.EvalDist.Monad.Basic

/-!
# Semantic Evaluation of Active Native `pqAtomicOps` HNDL Reductions (`ActiveEval`)

Untrusted, proof-side only (`std3` axioms only). Bridges the native `pqAtomicOps` DSL reductions
`hndlKemCcaActiveRed` and `hndlHkdfPrfActiveRed` (`ActiveProgs.lean`) to clean, DSL-free
creation-order `ProbComp` hybrid challenger games (`activeKemChalRun` and `activePrfChalRun`)
over `ActiveCoreState S`:

1. **Lean-level mirror types & exact `toV` encoding (§1):**
   `ActivePrin`, `ActiveKemSlot`, `ActiveSpk`, `ActiveOpk`, `ActivePKeys`, `ActiveInitSess`,
   `ActiveRespSess`, `DhTuple`, `ActivePrfEntry`, `ActiveCoreState`, together with the clean
   unbounded lookup helpers (`activeFirstSlotBelow`, `activeFirstSlot`, `activeFindPrfCache`,
   `activeAllTestedClean`).
2. **Pure `Expr.eval` lemmas (§2):**
   Exact evaluation of every pure helper in `ActiveProgs`, including the single-pass `foldrB`
   minimum-slot finder (`eFirstSlotBelow_eval`, `eFirstSlot_eval`) and post-game freshness
   (`eAllTestedClean_eval`).
3. **Polymorphic `StateT σ ProbComp` arm evaluation (§3):**
   Evaluates all 14 `KeyInd` arms, `genNormalSlotsC`, `genChalSlotsC`, `initiateCoreC`,
   `acceptCoreC`, and `hndlFinishC` once over arbitrary `(C : ChallengerOracle)` and
   `cImpl : QueryImpl C.spec (StateT σ ProbComp)`.
4. **Budget-invariant simulation & exact `evalDist` theorems (§4–§5):**
   Defines `dslKemCcaAdv` and `dslHkdfPrfAdv` (`CostedReduction.eval` wrappers) and proves
   `evalDist_kemIndCcaExp_dslKemCcaAdv` and `evalDist_hkdfPrfExp_dslHkdfPrfAdv` for every
   `BoundedAdv (KeyIndAdversary S) b` and `CryptoWellFormedPrimitivesδ P`, showing that all
   active-budget caps (`onCnt`, `M_id`, `M_spk`, `M_opk`, `M_send`, `M_recv`, `M_sess`, `remChal`)
   are exact no-ops on bounded adversaries.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr FinT Iface PB PTag
  PU32 Ty UniformSamplerTag Var bundleOfV bundleT bundleV drKeyOfV drKeyT drKeyV handlerImpl
  hdrOfV hdrT hdrV keyIndQenc keyIndQT keyIndRdec keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec
  sampleIndex sidOfV sidT sidV)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey F_X25519 HandshakeHdr
  KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput PrimBaseSpec PrimQuery Primitives
  QueryBudget SessionId Setup TAG_EC_DJB TAG_KYBER_1024 buildSecrets encodeEC encodeKEM
  isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery isKeyIndSendQuery keyIndSpec
  kyberCtLen kyberPkLen primBaseImpl primImpl sampleBytes32 sampleCoins32 sampleDRKey96
  sampleKemKeyGen sampleRandom64 sampleScalar32 word256ToBytes)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfQuery KemCcaQuery KemIndCca KemIndCcaAdv
  hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hkdfPrfExp hkdfPrfSpec kemCcaSpec kemIndCcaExp)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (sampleFin
  length_of_mem_support_sampleBytes32 length_of_mem_support_sampleCoins32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (bv256ToVec32 bv256ToVec32_toList hkdfPrfOracle
  kemCcaOracle pqHkdfPrfIface pqKemCcaIface word256ToBytes_bytesToKey32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt activeMDh activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk acceptCoreC bindV buIkB buOpkB?
  buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig caseOptV corruptIKArm ctrsT ctrlGroupT
  deriveRealHkdfC eAllTestedClean eAllTestedCleanMode eBoolEq eBuildSecrets3 eBuildSecrets4
  eCheckBundleProv eEmptyPb eEncodeEC1569 eEncodeKEM1569 eFX25519 eFinVal eFindHonestPrin
  eFindPrfCache eFirstSlot eFirstSlotBelow eIsAdvReg eIsHonestUncorrupted eIsSpkRevealed
  eKoskBundleOk eKoskSenderOk eNat2Eq eNat3Eq eOptPb32Eq eOptU32Eq eOr ePartnerKeysEq ePbEq
  ePbLen eResolveSigPk eSidEq eU32Eq eU32OfNat eZero32 evalSlotKdfPrfC genChalSlotsC
  genNormalSlotsC genOPKArm genSpkArm guardOnline hdEkAPk hdIkAPk hdKemCt hdOpkId? hdPqspkId
  hdSpkId hkdfPrfDecPlug hkdfPrfInitPlug hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfHandleC
  hndlHkdfPrfInitC hndlKemCcaActiveRed hndlKemCcaHandleC hndlKemCcaInitC hndlStateT hv incOnCtrl
  incOnState initFlagsT initPrinArm initSessT initiateCoreC isDkRand isDkReal isEkSk isFresh
  isOpkHon isPKeys isPqHon isRev isSid isSpkHon isTested kemCcaDecPlug kemCcaInitPlug kemChalInT
  kemSlotT keysGroupT ksCt ksRandSs ksSIdx ksSs0 letV mkState oeCons oeOpkPk oeOpkPkP8 oeOpkSk
  opkEntryT partnerKeysT peCorr peIk peIkP8 peSec pkEkA pkIkAP8 pkKemCt pkOpkP8? pkPeerIkP8
  pkPqspk pkSpkP8 pqOp prfCacheEntryT prinEntryT qPrim rAcceptFresh rBundle rCorr rDhSecrets
  rDrKey rHdr rInitPrin rInitUnfresh rNone rPk rSpkSk registerKeyArm replayGroupT respFlagsT
  respSessT revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm rsDkRand rsDkReal
  rsPKeys rsRev rsSenderHon rsSid rsTested sampBool sampBytes32 sampDRKey96 sampIndex sampRandom64
  seBIdx sePqPk sePqSk seRev seSlots seSpkPk seSpkPkP8 seSpkSk seenTripleT sessGroupT spkEntryT
  stAdv stBStar stChalIn stCtrl stCtrs stInitSess stKeys stOnCnt stOpks stPrfCache stPrins
  stRecvCnt stRemChal stReplay stRespSess stSStar stSecb stSeenTriples stSendCnt stSess stSpkCnt
  stSpks stUsedNoOpk stUsedOpk testSessionArm wkE wkV)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_eval exprRename
  exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)

/-! ## §1. Clean Lean Mirror Types, Encodings (`toV`), and Unbounded Lookup Helpers -/

/-- Principal entry with cached `pow8` (1-key mode). -/
structure ActivePrin where
  secIKA0   : Bytes
  ikAPk     : Bytes
  ikAPkP8   : Bytes
  corrupted : Bool
  deriving DecidableEq

/-- Pre-sampled KEM encapsulation slot `(sIdx, ct, ss0, randSs)`. -/
structure ActiveKemSlot where
  sIdx   : Nat
  ct     : Bytes
  ss0    : Bytes
  randSs : Bytes
  deriving DecidableEq

/-- PQSPK bundle entry with creation-order index `bIdx`, cached `pow8`, and reverse-ordered slots. -/
structure ActiveSpk where
  bIdx     : Nat
  spkSk    : Bytes
  spkPk    : Bytes
  spkPkP8  : Bytes
  pqSk     : Bytes
  pqPk     : Bytes
  revealed : Bool
  revSlots : List ActiveKemSlot
  deriving DecidableEq

/-- OPK entry with cached `pow8`. -/
structure ActiveOpk where
  opkSk    : Bytes
  opkPk    : Bytes
  opkPkP8  : Bytes
  consumed : Bool
  deriving DecidableEq

/-- Partner-comparison tuple with all EC `pow8` projections pre-cached. -/
structure ActivePKeys where
  ikAP8      : Bytes
  peerIkP8   : Bytes
  peerSpkP8  : Bytes
  peerOpkP8? : Option Bytes
  ekAPk      : Bytes
  peerPqspk  : Bytes
  kemCt      : Bytes
  deriving DecidableEq

/-- Initiator session record in the active creation-order game. -/
structure ActiveInitSess (S : Setup) where
  sid       : SessionId S
  fresh     : Bool
  spkHon    : Bool
  opkHon    : Bool
  pqspkHon  : Bool
  tested    : Bool
  revealed  : Bool
  pKeys     : ActivePKeys
  ekASk     : Bytes
  drKeyReal : DRKey
  drKeyRand : DRKey
  deriving DecidableEq

/-- Responder session record in the active creation-order game. -/
structure ActiveRespSess (S : Setup) where
  sid       : SessionId S
  senderHon : Bool
  tested    : Bool
  revealed  : Bool
  pKeys     : ActivePKeys
  drKeyReal : DRKey
  drKeyRand : DRKey
  deriving DecidableEq

/-- Public X25519 output tuple `(dh1, dh2, dh3, dh4?)` for HKDF-PRF caching. -/
abbrev DhTuple := Bytes × Bytes × Bytes × Option Bytes

/-- HKDF-PRF lazy random-function cache entry `((bIdx, sIdx), (dhTuple, dk))`. -/
abbrev ActivePrfEntry := (Nat × Nat) × DhTuple × DRKey

/-- Clean Lean-level creation-order HNDL game state (shared across `ActiveEval` and `ActiveHops`). -/
structure ActiveCoreState (S : Setup) where
  principals    : List (Nat × ActivePrin)
  spkBundles    : List ((Nat × Nat) × ActiveSpk)
  opkEntries    : List ((Nat × Nat × Nat) × ActiveOpk)
  advKeysP8     : List Bytes
  sessions      : List (ActiveInitSess S)
  respSessions  : List (ActiveRespSess S)
  usedRecvOPK   : List (Nat × Nat × Nat)
  usedRecvNoOPK : List (Nat × Nat × Nat)
  seenTriples   : List (Nat × UInt32 × UInt32 × Bytes)
  secb          : Bool
  spkCnt        : Nat
  sendCnt       : Nat
  recvCnt       : Nat
  prfCache      : List ActivePrfEntry

@[expose] def ActiveCoreState.empty (S : Setup) (secb : Bool) : ActiveCoreState S where
  principals    := []
  spkBundles    := []
  opkEntries    := []
  advKeysP8     := []
  sessions      := []
  respSessions  := []
  usedRecvOPK   := []
  usedRecvNoOPK := []
  seenTriples   := []
  secb          := secb
  spkCnt        := 0
  sendCnt       := 0
  recvCnt       := 0
  prfCache      := []

@[expose] def ActivePrin.toV (e : ActivePrin) : prinEntryT.denote :=
  (e.secIKA0, (e.ikAPk, (e.ikAPkP8, e.corrupted)))

@[expose] def ActiveKemSlot.toV (sl : ActiveKemSlot) : kemSlotT.denote :=
  (sl.sIdx, (sl.ct, (sl.ss0, sl.randSs)))

@[expose] def ActiveSpk.toV (e : ActiveSpk) : spkEntryT.denote :=
  ((e.bIdx, (e.spkSk, (e.spkPk, e.spkPkP8))),
    (e.pqSk, (e.pqPk, (e.revealed, e.revSlots.map ActiveKemSlot.toV))))

@[expose] def ActiveOpk.toV (e : ActiveOpk) : opkEntryT.denote :=
  (e.opkSk, (e.opkPk, (e.opkPkP8, e.consumed)))

@[expose] def ActivePKeys.toV (p : ActivePKeys) : partnerKeysT.denote :=
  (p.ikAP8, (p.peerIkP8, (p.peerSpkP8, (p.peerOpkP8?, (p.ekAPk, (p.peerPqspk, p.kemCt))))))

@[expose] def ActiveInitSess.toV {S : Setup} (s : ActiveInitSess S) : (initSessT S).denote :=
  ((sidV s.sid, (s.fresh, (s.spkHon, (s.opkHon, (s.pqspkHon, (s.tested, s.revealed)))))),
    (s.pKeys.toV, (s.ekASk, (drKeyV s.drKeyReal, drKeyV s.drKeyRand))))

@[expose] def ActiveRespSess.toV {S : Setup} (r : ActiveRespSess S) : (respSessT S).denote :=
  ((sidV r.sid, (r.senderHon, (r.tested, r.revealed))),
    (r.pKeys.toV, (drKeyV r.drKeyReal, drKeyV r.drKeyRand)))

@[expose] def activePrfEntryToV (e : ActivePrfEntry) : prfCacheEntryT.denote :=
  (e.1, (e.2.1, drKeyV e.2.2))

@[expose] def ActiveCoreState.toV {S : Setup} (st : ActiveCoreState S)
    (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes) (onCnt remChal : Nat) :
    (hndlStateT S).denote :=
  (((st.principals.map fun p => (p.1, p.2.toV),
     (st.spkBundles.map fun p => (p.1, p.2.toV),
      (st.opkEntries.map fun p => (p.1, p.2.toV), st.advKeysP8))),
    (st.sessions.map ActiveInitSess.toV, st.respSessions.map ActiveRespSess.toV)),
   ((st.usedRecvOPK, (st.usedRecvNoOPK, st.seenTriples)),
    (st.secb, (bStar, (sStar, (chalIn,
      ((onCnt, (st.spkCnt, (st.sendCnt, (st.recvCnt, remChal)))),
       st.prfCache.map activePrfEntryToV)))))))

@[expose] def activeFindHonestPrin (prins : List (Nat × ActivePrin)) (pkP8 : Bytes) :
    Option (Nat × ActivePrin) :=
  prins.find? fun (_, e) => pkP8 == e.ikAPkP8

@[expose] def activeIsHonestUncorrupted (prins : List (Nat × ActivePrin)) (pkP8 : Bytes) : Bool :=
  match activeFindHonestPrin prins pkP8 with
  | none => false
  | some (_, e) => !e.corrupted

@[expose] def activeResolveSigPk (prins : List (Nat × ActivePrin)) (ikB ikBP8 : Bytes) : Bytes :=
  match activeFindHonestPrin prins ikBP8 with
  | none => ikB
  | some (_, e) => e.ikAPk

@[expose] def activeIsAdvReg (advP8 : List Bytes) (pkP8 : Bytes) : Bool :=
  advP8.any fun p => pkP8 == p

@[expose] def activeKoskBundleOk (prins : List (Nat × ActivePrin))
    (spks : List ((Nat × Nat) × ActiveSpk)) (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (advP8 : List Bytes) (ikBP8 spkBP8 : Bytes) (opkBP8? : Option Bytes) : Bool :=
  ((activeFindHonestPrin prins ikBP8).isSome || activeIsAdvReg advP8 ikBP8) &&
  (spks.any (fun (_, b) => spkBP8 == b.spkPkP8) || activeIsAdvReg advP8 spkBP8) &&
  match opkBP8? with
  | none => true
  | some p8 => opks.any (fun (_, o) => p8 == o.opkPkP8) || activeIsAdvReg advP8 p8

@[expose] def activeKoskSenderOk (prins : List (Nat × ActivePrin)) (advP8 : List Bytes)
    (ikAP8 : Bytes) : Bool :=
  (activeFindHonestPrin prins ikAP8).isSome || activeIsAdvReg advP8 ikAP8

@[expose] def activeCheckBundleProv (prins : List (Nat × ActivePrin))
    (spks : List ((Nat × Nat) × ActiveSpk)) (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (ikBP8 spkBP8 : Bytes) (opkBP8? : Option Bytes) (pqspkB : Bytes) : Bool × Bool × Bool :=
  match activeFindHonestPrin prins ikBP8 with
  | none => (false, false, false)
  | some (k, _) =>
      let spkH := spks.any fun ((u, _), b) => u == k && spkBP8 == b.spkPkP8
      let pqH := spks.any fun ((u, _), b) => u == k && pqspkB == b.pqPk
      let opkH := match opkBP8? with
        | none => false
        | some p8 => opks.any fun ((u, _, _), o) => u == k && p8 == o.opkPkP8
      (spkH, opkH, pqH)

@[expose] def activeIsSpkRevealed (spks : List ((Nat × Nat) × ActiveSpk)) (pkP8 : Bytes) : Bool :=
  spks.any fun (_, b) => b.revealed && pkP8 == b.spkPkP8

/-- Smallest-`sIdx` slot in `revSlots.reverse` with `bIdx * M_send + sl.sIdx < kCutoff` and `ct == sl.ct`. -/
@[expose] def activeFirstSlotBelow (M_send : Nat) (revSlots : List ActiveKemSlot)
    (bIdx kCutoff : Nat) (ct : Bytes) : Option ActiveKemSlot :=
  revSlots.reverse.find? fun sl => decide (bIdx * M_send + sl.sIdx < kCutoff) && (ct == sl.ct)

/-- Smallest-`sIdx` slot in `revSlots.reverse` with `ct == sl.ct`. -/
@[expose] def activeFirstSlot (revSlots : List ActiveKemSlot) (ct : Bytes) : Option ActiveKemSlot :=
  revSlots.reverse.find? fun sl => ct == sl.ct

/-- Lookup in `prfCache` for `((bIdx, sIdx), dhTuple)`. -/
@[expose] def activeFindPrfCache (cache : List ActivePrfEntry) (bIdx sIdx : Nat)
    (dh : DhTuple) : Option DRKey :=
  (cache.find? fun e => e.1 == (bIdx, sIdx) && e.2.1 == dh).map (fun e => e.2.2)

/-- Post-game freshness check (`useRo = false` HNDL or `useRo = true` classical) on `ActiveCoreState`. -/
@[expose] def activeAllTestedCleanMode {S : Setup} (useRo : Bool) (st : ActiveCoreState S) : Bool :=
  let initOk := !st.sessions.any fun s =>
    s.tested &&
      !(let corr :=
          if useRo then
            s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
              (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
          else s.fresh && s.pqspkHon
        corr && !s.revealed &&
          !st.respSessions.any fun r => (s.pKeys == r.pKeys) && !(r.senderHon && !r.revealed))
  let respOk := !st.respSessions.any fun r =>
    r.tested &&
      !(!r.revealed && r.senderHon &&
        if st.sessions.any fun s => s.pKeys == r.pKeys then
          !st.sessions.any fun s =>
            (s.pKeys == r.pKeys) &&
              !(!s.revealed &&
                if useRo then
                  s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
                    (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
                else s.fresh && s.pqspkHon)
        else if useRo then
          activeIsHonestUncorrupted st.principals r.pKeys.ikAP8 &&
            !activeIsSpkRevealed st.spkBundles r.pKeys.peerSpkP8
        else false)
  initOk && respOk

@[expose] def activeAllTestedClean {S : Setup} (hybridCheck : Bool) (st : ActiveCoreState S) : Bool :=
  if hybridCheck then activeAllTestedCleanMode true st && activeAllTestedCleanMode false st
  else activeAllTestedCleanMode false st

/-- Convert a 32-byte `DhTuple` into `SignalPqxdh.Hndl.HkdfPrfQuery` via `bytesToKey32`. -/
@[expose] def dhTupleToPrfQuery (dh : DhTuple) : HkdfPrfQuery :=
  match dh.2.2.2 with
  | none =>
      .eval3 (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.2.1.map UInt8.toBitVec)))
  | some dh4 =>
      .eval4 (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh4.map UInt8.toBitVec)))

theorem dhTupleToPrfQuery_buildIkm {dh : DhTuple}
    (h1 : dh.1.length = 32) (h2 : dh.2.1.length = 32) (h3 : dh.2.2.1.length = 32)
    (h4 : ∀ d, dh.2.2.2 = some d → d.length = 32) (ss : Bytes) :
    (dhTupleToPrfQuery dh).buildIkm ss = buildSecrets dh.1 dh.2.1 dh.2.2.1 dh.2.2.2 ss := by
  rcases dh with ⟨d1, d2, d3, d4?⟩
  cases d4? with
  | none =>
      simp only [dhTupleToPrfQuery, HkdfPrfQuery.buildIkm, bv256ToVec32_toList]
      rw [word256ToBytes_bytesToKey32 d1 h1, word256ToBytes_bytesToKey32 d2 h2,
        word256ToBytes_bytesToKey32 d3 h3]
  | some d4 =>
      simp only [dhTupleToPrfQuery, HkdfPrfQuery.buildIkm, bv256ToVec32_toList]
      rw [word256ToBytes_bytesToKey32 d1 h1, word256ToBytes_bytesToKey32 d2 h2,
        word256ToBytes_bytesToKey32 d3 h3, word256ToBytes_bytesToKey32 d4 (h4 d4 rfl)]

theorem dhTupleToPrfQuery_inj {a b : DhTuple}
    (ha1 : a.1.length = 32) (ha2 : a.2.1.length = 32) (ha3 : a.2.2.1.length = 32)
    (ha4 : ∀ d, a.2.2.2 = some d → d.length = 32)
    (hb1 : b.1.length = 32) (hb2 : b.2.1.length = 32) (hb3 : b.2.2.1.length = 32)
    (hb4 : ∀ d, b.2.2.2 = some d → d.length = 32)
    (heq : dhTupleToPrfQuery a = dhTupleToPrfQuery b) : a = b := by
  rcases a with ⟨a1, a2, a3, a4?⟩
  rcases b with ⟨b1, b2, b3, b4?⟩
  cases a4? with
  | none =>
      cases b4? with
      | none =>
          simp only [dhTupleToPrfQuery, HkdfPrfQuery.eval3.injEq] at heq
          have h1 := congrArg List.Vector.toList heq.1
          have h2 := congrArg List.Vector.toList heq.2.1
          have h3 := congrArg List.Vector.toList heq.2.2
          simp only [bv256ToVec32_toList] at h1 h2 h3
          rw [word256ToBytes_bytesToKey32 a1 ha1, word256ToBytes_bytesToKey32 b1 hb1] at h1
          rw [word256ToBytes_bytesToKey32 a2 ha2, word256ToBytes_bytesToKey32 b2 hb2] at h2
          rw [word256ToBytes_bytesToKey32 a3 ha3, word256ToBytes_bytesToKey32 b3 hb3] at h3
          rw [h1, h2, h3]
      | some _ => simp [dhTupleToPrfQuery] at heq
  | some a4 =>
      cases b4? with
      | none => simp [dhTupleToPrfQuery] at heq
      | some b4 =>
          simp only [dhTupleToPrfQuery, HkdfPrfQuery.eval4.injEq] at heq
          have h1 := congrArg List.Vector.toList heq.1
          have h2 := congrArg List.Vector.toList heq.2.1
          have h3 := congrArg List.Vector.toList heq.2.2.1
          have h4 := congrArg List.Vector.toList heq.2.2.2
          simp only [bv256ToVec32_toList] at h1 h2 h3 h4
          rw [word256ToBytes_bytesToKey32 a1 ha1, word256ToBytes_bytesToKey32 b1 hb1] at h1
          rw [word256ToBytes_bytesToKey32 a2 ha2, word256ToBytes_bytesToKey32 b2 hb2] at h2
          rw [word256ToBytes_bytesToKey32 a3 ha3, word256ToBytes_bytesToKey32 b3 hb3] at h3
          rw [word256ToBytes_bytesToKey32 a4 (ha4 a4 rfl),
            word256ToBytes_bytesToKey32 b4 (hb4 b4 rfl)] at h4
          rw [h1, h2, h3, h4]

/-! ## §2. Pure `Expr.eval` Lemmas (`foldrB` minimum-slot finder, lookups, freshness) -/

private theorem wkE_eval {Γ : List (Ty pqAtomicSig)} {σ τ : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ τ) (x : σ.denote) (ρ : Env Γ) :
    (wkE e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e (fun v => .succ v) ρ (.cons x ρ) (fun _ => rfl)

private theorem eOr_eval {Γ : List (Ty pqAtomicSig)} (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (eOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  simp only [eOr, Expr.eval]; cases a.eval ρ <;> rfl

private theorem eBoolEq_eval {Γ : List (Ty pqAtomicSig)} (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (eBoolEq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eBoolEq, Expr.eval]; cases a.eval ρ <;> cases b.eval ρ <;> rfl

private theorem eNat2Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ : Env Γ) :
    (eNat2Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eNat2Eq, Expr.eval]
  have h : ∀ (x y : Nat × Nat), (decide (x.1 = y.1) && decide (x.2 = y.2)) = (x == y) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩; by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
  exact h (a.eval ρ) (b.eval ρ)

private theorem eNat3Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) (ρ : Env Γ) :
    (eNat3Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eNat3Eq, Expr.eval, eNat2Eq_eval]
  have h : ∀ (x y : Nat × Nat × Nat),
      (decide (x.1 = y.1) && (x.2 == y.2)) = (x == y) := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]
  exact h (a.eval ρ) (b.eval ρ)

private theorem eOptPb32Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ) :
    (eOptPb32Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eOptPb32Eq, Expr.eval]
  cases ha : a.eval ρ with
  | none => cases hb : b.eval ρ <;> rfl
  | some x => dsimp only; rw [wkE_eval]; cases hb : b.eval ρ <;> rfl

private theorem eOptU32Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.opt PU32)) (ρ : Env Γ) :
    (eOptU32Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eOptU32Eq, Expr.eval]
  cases ha : a.eval ρ with
  | none => cases hb : b.eval ρ <;> rfl
  | some x => dsimp only; rw [wkE_eval]; cases hb : b.eval ρ <;> rfl

private theorem eEncodeEC1569_eval {Γ : List (Ty pqAtomicSig)} (pk : Expr pqAtomicOps Γ (PB 32))
    (ρ : Env Γ) : (eEncodeEC1569 pk).eval ρ = encodeEC (pk.eval ρ) := rfl

private theorem eEncodeKEM1569_eval {Γ : List (Ty pqAtomicSig)} (pk : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) : (eEncodeKEM1569 pk).eval ρ = encodeKEM (pk.eval ρ) := rfl

private theorem eBuildSecrets3_eval {Γ : List (Ty pqAtomicSig)}
    (dh1 dh2 dh3 ss : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    (eBuildSecrets3 dh1 dh2 dh3 ss).eval ρ =
      buildSecrets (dh1.eval ρ) (dh2.eval ρ) (dh3.eval ρ) none (ss.eval ρ) := rfl

private theorem eBuildSecrets4_eval {Γ : List (Ty pqAtomicSig)}
    (dh1 dh2 dh3 dh4 ss : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    (eBuildSecrets4 dh1 dh2 dh3 dh4 ss).eval ρ =
      buildSecrets (dh1.eval ρ) (dh2.eval ρ) (dh3.eval ρ) (some (dh4.eval ρ)) (ss.eval ρ) := rfl

private theorem eSidEq_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (sidT S)) (ρ : Env Γ) :
    (eSidEq S a b).eval ρ = (sidOfV (a.eval ρ) == sidOfV (b.eval ρ)) := by
  simp only [eSidEq, Expr.eval]
  rcases ha : a.eval ρ with ⟨u1, i1⟩ | (⟨u1, i1⟩ | (⟨k1, j1, o1⟩ | ⟨k1, j1, l1⟩))
  · dsimp only; rw [wkE_eval]
    rcases hb : b.eval ρ with ⟨u2, i2⟩ | (⟨u2, i2⟩ | (⟨k2, j2, o2⟩ | ⟨k2, j2, l2⟩))
    · simp only [sidOfV, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval, BEq.beq]
      by_cases hu : u1 = u2 <;> by_cases hi : i1 = i2 <;> simp [hu, hi]
    · rfl
    · rfl
    · rfl
  · simp only [Env.get, wkE_eval]
    rcases hb : b.eval ρ with ⟨u2, i2⟩ | (⟨u2, i2⟩ | (⟨k2, j2, o2⟩ | ⟨k2, j2, l2⟩))
    · rfl
    · simp only [sidOfV, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval, BEq.beq]
      by_cases hu : u1 = u2 <;> by_cases hi : i1 = i2 <;> simp [hu, hi]
    · rfl
    · rfl
  · simp only [Env.get, wkE_eval]
    rcases hb : b.eval ρ with ⟨u2, i2⟩ | (⟨u2, i2⟩ | (⟨k2, j2, o2⟩ | ⟨k2, j2, l2⟩))
    · rfl
    · rfl
    · simp only [sidOfV, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval, BEq.beq]
      by_cases hk : k1 = k2 <;> by_cases hj : j1 = j2 <;> by_cases ho : o1 = o2 <;> simp [hk, hj, ho]
    · rfl
  · simp only [Env.get, wkE_eval]
    rcases hb : b.eval ρ with ⟨u2, i2⟩ | (⟨u2, i2⟩ | (⟨k2, j2, o2⟩ | ⟨k2, j2, l2⟩))
    · rfl
    · rfl
    · rfl
    · simp only [sidOfV, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval, BEq.beq]
      by_cases hk : k1 = k2 <;> by_cases hj : j1 = j2 <;> by_cases hl : l1 = l2 <;> simp [hk, hj, hl]

private theorem sidOfV_sidV {S : Setup} (s : SessionId S) :
    @sidOfV 0 Empty S (@sidV 0 Empty S s) = s := by
  cases s <;> rfl

private theorem ePartnerKeysEq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ partnerKeysT) (ρ : Env Γ) (pa pb : ActivePKeys)
    (ha : a.eval ρ = pa.toV) (hb : b.eval ρ = pb.toV) :
    (ePartnerKeysEq a b).eval ρ = (pa == pb) := by
  simp only [ePartnerKeysEq, ePbEq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?, pkEkA, pkPqspk,
    pkKemCt, Expr.eval, eOptPb32Eq_eval, ha, hb, ActivePKeys.toV, pqAtomicOps, AtomicPureOp.eval]
  rcases pa with ⟨a1, a2, a3, a4, a5, a6, a7⟩
  rcases pb with ⟨b1, b2, b3, b4, b5, b6, b7⟩
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

private theorem list_find?_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? (fun x => p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases p (f x) <;> simp [ih]

private theorem list_any_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).any p = l.any (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def foldrFirstStep {α : Type} (p : α → Bool) (x : α) (acc : Option α) : Option α :=
  match acc with
  | none => if p x then some x else none
  | some y => some y

private theorem foldr_first_eq_reverse_find? {α : Type} (p : α → Bool) (l : List α) :
    l.foldr (foldrFirstStep p) none = l.reverse.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, ih, List.reverse_cons, List.find?_append, foldrFirstStep]
      cases xs.reverse.find? p with
      | some y => rfl
      | none =>
          simp only [Option.none_or, List.find?_cons, List.find?_nil]
          cases p x <;> rfl

private theorem eFirstSlotBelow_eval {Γ : List (Ty pqAtomicSig)} (M_send : Nat)
    (revSlotsE : Expr pqAtomicOps Γ (.list kemSlotT))
    (bIdxE kCutoffE : Expr pqAtomicOps Γ .nat) (ctE : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) (revSlots : List ActiveKemSlot)
    (hSlots : revSlotsE.eval ρ = revSlots.map ActiveKemSlot.toV)
    (hLen : revSlots.length ≤ M_send) :
    (eFirstSlotBelow M_send revSlotsE bIdxE kCutoffE ctE).eval ρ =
      (activeFirstSlotBelow M_send revSlots (bIdxE.eval ρ) (kCutoffE.eval ρ) (ctE.eval ρ)).map
        ActiveKemSlot.toV := by
  simp only [eFirstSlotBelow, Expr.eval, hSlots,
    List.take_of_length_le (by simpa using hLen : (revSlots.map ActiveKemSlot.toV).length ≤ M_send)]
  refine Eq.trans (congrArg (fun f => List.foldr f none (revSlots.map ActiveKemSlot.toV))
    (show _ = foldrFirstStep (fun x : kemSlotT.denote =>
        decide (bIdxE.eval ρ * M_send + x.1 < kCutoffE.eval ρ) && (ctE.eval ρ == x.2.1)) from
      funext fun x => funext fun acc => by
        cases acc with
        | some y => rfl
        | none =>
            simp only [foldrFirstStep, ePbEq, pqOp, ksSIdx, ksCt, Expr.eval, Env.get, wkE_eval,
              pqAtomicOps, AtomicPureOp.eval, Nat.mul_comm M_send])) ?_
  rw [foldr_first_eq_reverse_find?, ← List.map_reverse, list_find?_map]
  rfl

private theorem eFirstSlot_eval {Γ : List (Ty pqAtomicSig)} (M_send : Nat)
    (revSlotsE : Expr pqAtomicOps Γ (.list kemSlotT)) (ctE : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) (revSlots : List ActiveKemSlot)
    (hSlots : revSlotsE.eval ρ = revSlots.map ActiveKemSlot.toV)
    (hLen : revSlots.length ≤ M_send) :
    (eFirstSlot M_send revSlotsE ctE).eval ρ =
      (activeFirstSlot revSlots (ctE.eval ρ)).map ActiveKemSlot.toV := by
  simp only [eFirstSlot, Expr.eval, hSlots,
    List.take_of_length_le (by simpa using hLen : (revSlots.map ActiveKemSlot.toV).length ≤ M_send)]
  refine Eq.trans (congrArg (fun f => List.foldr f none (revSlots.map ActiveKemSlot.toV))
    (show _ = foldrFirstStep (fun x : kemSlotT.denote => ctE.eval ρ == x.2.1) from
      funext fun x => funext fun acc => by
        cases acc with
        | some y => rfl
        | none =>
            simp only [foldrFirstStep, ePbEq, pqOp, ksCt, Expr.eval, Env.get, wkE_eval,
              pqAtomicOps, AtomicPureOp.eval])) ?_
  rw [foldr_first_eq_reverse_find?, ← List.map_reverse, list_find?_map]
  rfl

private theorem eFindHonestPrin_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hLen : prins.length ≤ M_id) :
    (eFindHonestPrin M_id prinsE pkP8E).eval ρ =
      (activeFindHonestPrin prins (pkP8E.eval ρ)).map fun p => (p.1, p.2.toV) := by
  simp only [eFindHonestPrin, ePbEq, pqOp, peIkP8, Expr.eval, hPrins,
    List.take_of_length_le (by simpa using hLen : (prins.map fun p => (p.1, p.2.toV)).length ≤ M_id),
    wkE_eval, list_find?_map]
  rfl

private theorem eIsHonestUncorrupted_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hLen : prins.length ≤ M_id) :
    (eIsHonestUncorrupted M_id prinsE pkP8E).eval ρ =
      activeIsHonestUncorrupted prins (pkP8E.eval ρ) := by
  simp only [eIsHonestUncorrupted, peCorr, Expr.eval,
    eFindHonestPrin_eval M_id prinsE pkP8E ρ prins hPrins hLen, activeIsHonestUncorrupted]
  cases activeFindHonestPrin prins (pkP8E.eval ρ) <;> rfl

private theorem eResolveSigPk_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (ikBE ikBP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hLen : prins.length ≤ M_id) :
    (eResolveSigPk M_id prinsE ikBE ikBP8E).eval ρ =
      activeResolveSigPk prins (ikBE.eval ρ) (ikBP8E.eval ρ) := by
  simp only [eResolveSigPk, peIk, Expr.eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLen, activeResolveSigPk]
  cases activeFindHonestPrin prins (ikBP8E.eval ρ) <;> rfl

private theorem eIsAdvReg_eval {Γ : List (Ty pqAtomicSig)} (M_on : Nat)
    (advE : Expr pqAtomicOps Γ (.list (PB 32))) (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (hLen : (advE.eval ρ).length ≤ M_on) :
    (eIsAdvReg M_on advE pkP8E).eval ρ = activeIsAdvReg (advE.eval ρ) (pkP8E.eval ρ) := by
  simp only [eIsAdvReg, ePbEq, pqOp, Expr.eval, List.take_of_length_le hLen, wkE_eval]
  rfl

private theorem eKoskBundleOk_eval {Γ : List (Ty pqAtomicSig)} (M_id M_spk M_opk M_on : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (advE : Expr pqAtomicOps Γ (.list (PB 32)))
    (ikBP8E spkBP8E : Expr pqAtomicOps Γ (PB 32))
    (opkBP8E : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV))
    (hOpks : opksE.eval ρ = opks.map fun p => (p.1, p.2.toV))
    (hLenP : prins.length ≤ M_id) (hLenS : spks.length ≤ M_spk)
    (hLenO : opks.length ≤ M_opk) (hLenA : (advE.eval ρ).length ≤ M_on) :
    (eKoskBundleOk M_id M_spk M_opk M_on prinsE spksE opksE advE ikBP8E spkBP8E opkBP8E).eval ρ =
      activeKoskBundleOk prins spks opks (advE.eval ρ) (ikBP8E.eval ρ) (spkBP8E.eval ρ)
        (opkBP8E.eval ρ) := by
  simp only [eKoskBundleOk, activeKoskBundleOk, Expr.eval, eOr_eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLenP,
    eIsAdvReg_eval M_on advE _ ρ hLenA]
  rw [← Bool.and_assoc]
  congr 1
  · congr 1
    · congr 1; cases activeFindHonestPrin prins (ikBP8E.eval ρ) <;> rfl
    · congr 1
      rw [hSpks, List.take_of_length_le (by simpa using hLenS), list_any_map]
      congr 1; funext ⟨_, b⟩; simp only [ePbEq, pqOp, seSpkPkP8, Expr.eval, wkE_eval]; rfl
  · cases hO : opkBP8E.eval ρ with
    | none => rfl
    | some p8 =>
        dsimp only
        rw [eIsAdvReg_eval M_on (wkE advE) (.var .zero) (.cons p8 ρ) (by rw [wkE_eval]; exact hLenA),
          wkE_eval, wkE_eval, hOpks, List.take_of_length_le (by simpa using hLenO), list_any_map]
        rfl

private theorem eKoskSenderOk_eval {Γ : List (Ty pqAtomicSig)} (M_id M_on : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (advE : Expr pqAtomicOps Γ (.list (PB 32)))
    (ikAP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hLenP : prins.length ≤ M_id) (hLenA : (advE.eval ρ).length ≤ M_on) :
    (eKoskSenderOk M_id M_on prinsE advE ikAP8E).eval ρ =
      activeKoskSenderOk prins (advE.eval ρ) (ikAP8E.eval ρ) := by
  simp only [eKoskSenderOk, activeKoskSenderOk, Expr.eval, eOr_eval,
    eFindHonestPrin_eval M_id prinsE ikAP8E ρ prins hPrins hLenP,
    eIsAdvReg_eval M_on advE ikAP8E ρ hLenA]
  cases activeFindHonestPrin prins (ikAP8E.eval ρ) <;> rfl

private theorem eCheckBundleProv_eval {Γ : List (Ty pqAtomicSig)} (M_id M_spk M_opk : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (ikBP8E spkBP8E : Expr pqAtomicOps Γ (PB 32))
    (opkBP8E : Expr pqAtomicOps Γ (.opt (PB 32)))
    (pqspkBE : Expr pqAtomicOps Γ (PB 1568)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV))
    (hOpks : opksE.eval ρ = opks.map fun p => (p.1, p.2.toV))
    (hLenP : prins.length ≤ M_id) (hLenS : spks.length ≤ M_spk) (hLenO : opks.length ≤ M_opk) :
    (eCheckBundleProv M_id M_spk M_opk prinsE spksE opksE ikBP8E spkBP8E opkBP8E pqspkBE).eval ρ =
      activeCheckBundleProv prins spks opks (ikBP8E.eval ρ) (spkBP8E.eval ρ)
        (opkBP8E.eval ρ) (pqspkBE.eval ρ) := by
  simp only [eCheckBundleProv, activeCheckBundleProv, Expr.eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLenP]
  cases activeFindHonestPrin prins (ikBP8E.eval ρ) with
  | none => rfl
  | some p =>
      rcases p with ⟨k, e⟩
      simp only [Option.map_some, wkE_eval, hSpks,
        List.take_of_length_le (by simpa using hLenS : (spks.map fun p => (p.1, p.2.toV)).length ≤ M_spk),
        list_any_map]
      congr 1
      · congr 1; funext ⟨⟨u, _⟩, b⟩
        simp only [ePbEq, pqOp, seSpkPkP8, Expr.eval, wkE_eval]; rfl
      · congr 1
        · cases hO : opkBP8E.eval ρ with
          | none => rfl
          | some p8 =>
              simp only [hOpks,
                List.take_of_length_le (by simpa using hLenO : (opks.map fun p => (p.1, p.2.toV)).length ≤ M_opk),
                list_any_map]
              rfl
        · congr 1; funext ⟨⟨u, _⟩, b⟩
          simp only [ePbEq, pqOp, sePqPk, Expr.eval, wkE_eval]; rfl

private theorem eIsSpkRevealed_eval {Γ : List (Ty pqAtomicSig)} (M_spk : Nat)
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (spks : List ((Nat × Nat) × ActiveSpk))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV))
    (hLenS : spks.length ≤ M_spk) :
    (eIsSpkRevealed M_spk spksE pkP8E).eval ρ = activeIsSpkRevealed spks (pkP8E.eval ρ) := by
  simp only [eIsSpkRevealed, activeIsSpkRevealed, Expr.eval, hSpks,
    List.take_of_length_le (by simpa using hLenS : (spks.map fun p => (p.1, p.2.toV)).length ≤ M_spk),
    list_any_map]
  congr 1; funext ⟨_, b⟩
  simp only [ePbEq, pqOp, seRev, seSpkPkP8, Expr.eval, wkE_eval]; rfl

private theorem eFindPrfCache_eval {Γ : List (Ty pqAtomicSig)} (M_sess : Nat)
    (cacheE : Expr pqAtomicOps Γ (.list prfCacheEntryT))
    (bIdxE sIdxE : Expr pqAtomicOps Γ .nat)
    (dh1E dh2E dh3E : Expr pqAtomicOps Γ (PB 32))
    (dh4E : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ)
    (cache : List ActivePrfEntry)
    (hCache : cacheE.eval ρ = cache.map activePrfEntryToV)
    (hLen : cache.length ≤ M_sess) :
    (eFindPrfCache M_sess cacheE bIdxE sIdxE dh1E dh2E dh3E dh4E).eval ρ =
      (activeFindPrfCache cache (bIdxE.eval ρ) (sIdxE.eval ρ)
        (dh1E.eval ρ, dh2E.eval ρ, dh3E.eval ρ, dh4E.eval ρ)).map drKeyV := by
  simp only [eFindPrfCache, activeFindPrfCache, Expr.eval, hCache,
    List.take_of_length_le (by simpa using hLen : (cache.map activePrfEntryToV).length ≤ M_sess),
    list_find?_map]
  have hF :
      (cache.find? fun x =>
        (eNat2Eq (Expr.var Var.zero).fst ((wkE bIdxE).pair (wkE sIdxE))).eval (.cons (activePrfEntryToV x) ρ) &&
          ((ePbEq 32 32 (wkE (wkE dh1E)) (Expr.var Var.zero).fst).eval
              (.cons ((Env.cons (activePrfEntryToV x) ρ).get .zero).2.1 (.cons (activePrfEntryToV x) ρ)) &&
            ((ePbEq 32 32 (wkE (wkE dh2E)) (Expr.var Var.zero).snd.fst).eval
                (.cons ((Env.cons (activePrfEntryToV x) ρ).get .zero).2.1 (.cons (activePrfEntryToV x) ρ)) &&
              ((ePbEq 32 32 (wkE (wkE dh3E)) (Expr.var Var.zero).snd.snd.fst).eval
                  (.cons ((Env.cons (activePrfEntryToV x) ρ).get .zero).2.1 (.cons (activePrfEntryToV x) ρ)) &&
                (eOptPb32Eq (wkE (wkE dh4E)) (Expr.var Var.zero).snd.snd.snd).eval
                  (.cons ((Env.cons (activePrfEntryToV x) ρ).get .zero).2.1 (.cons (activePrfEntryToV x) ρ)))))) =
      cache.find? (fun e => e.1 == (bIdxE.eval ρ, sIdxE.eval ρ) &&
        e.2.1 == (dh1E.eval ρ, dh2E.eval ρ, dh3E.eval ρ, dh4E.eval ρ)) := by
    congr 1; funext ⟨⟨b1, s1⟩, ⟨d1, d2, d3, d4?⟩, dk⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Expr.eval, Env.get, eNat2Eq_eval, eOptPb32Eq_eval, ePbEq, pqOp,
      wkE_eval, activePrfEntryToV, pqAtomicOps, AtomicPureOp.eval, beq_iff_eq, Prod.mk.injEq]
    exact ⟨fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h1.symm, h2.symm, h3.symm, h4.symm⟩,
           fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h1.symm, h2.symm, h3.symm, h4.symm⟩⟩
  rw [hF]
  cases cache.find? (fun e => e.1 == (bIdxE.eval ρ, sIdxE.eval ρ) &&
      e.2.1 == (dh1E.eval ρ, dh2E.eval ρ, dh3E.eval ρ, dh4E.eval ρ)) <;> rfl

private theorem eAllTestedCleanMode_eval {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (useRo : Bool) (stE : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ)
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal : Nat)
    (hSt : stE.eval ρ = st.toV bStar sStar chalIn onCnt remChal)
    (hLenP : st.principals.length ≤ activeMId S b)
    (hLenS : st.spkBundles.length ≤ activeMSpk S b)
    (hLenI : st.sessions.length ≤ activeMSend S b)
    (hLenR : st.respSessions.length ≤ activeMRecv S b) :
    (eAllTestedCleanMode S b useRo stE).eval ρ = activeAllTestedCleanMode useRo st := by
  have hI : (stInitSess stE).eval ρ = st.sessions.map ActiveInitSess.toV := by
    simp [stInitSess, stSess, Expr.eval, hSt, ActiveCoreState.toV]
  have hR : (stRespSess stE).eval ρ = st.respSessions.map ActiveRespSess.toV := by
    simp [stRespSess, stSess, Expr.eval, hSt, ActiveCoreState.toV]
  unfold eAllTestedCleanMode activeAllTestedCleanMode
  dsimp only [Expr.eval]
  congr 1
  · congr 1
    rw [hI, List.take_of_length_le (by simpa using hLenI), list_any_map]
    congr 1; funext s
    rw [wkE_eval, hSt]
    have hCorr :
        ((if useRo then
            (isFresh (.var (.succ .zero))).and
              (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero))
                  (pkPeerIkP8 (isPKeys (.var (.succ .zero)))))
                (eOr ((isSpkHon (.var (.succ .zero))).and
                    (eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero))
                      (pkSpkP8 (isPKeys (.var (.succ .zero))))).not)
                  (isOpkHon (.var (.succ .zero)))))
          else (isFresh (.var (.succ .zero))).and (isPqHon (.var (.succ .zero)))).eval
            (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ))) =
        (if useRo then
          s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
            (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
        else s.fresh && s.pqspkHon) := by
      cases useRo
      · rfl
      · have hP0 : (stPrins (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
            (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ)) =
            st.principals.map fun p => (p.1, p.2.toV) := by
          simp [stPrins, stKeys, Expr.eval, Env.get, ActiveCoreState.toV]
        have hS0 : (stSpks (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
            (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ)) =
            st.spkBundles.map fun p => (p.1, p.2.toV) := by
          simp [stSpks, stKeys, Expr.eval, Env.get, ActiveCoreState.toV]
        simp only [↓reduceIte, Expr.eval, eOr_eval,
          eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals hP0 hLenP,
          eIsSpkRevealed_eval (activeMSpk S b) _ _ _ st.spkBundles hS0 hLenS,
          Bool.or_assoc]
        rfl
    have hRS : (stRespSess (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
        (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ)) =
        st.respSessions.map ActiveRespSess.toV := by
      simp [stRespSess, stSess, Expr.eval, Env.get, ActiveCoreState.toV]
    have hRespEq :
        (st.respSessions.any fun r =>
          (ePartnerKeysEq (isPKeys (wkE (.var (.succ .zero)))) (rsPKeys (.var .zero))).eval
              (.cons r.toV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ))) &&
            !((rsSenderHon (.var .zero)).eval
                (.cons r.toV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ))) &&
              !(rsRev (.var .zero)).eval
                (.cons r.toV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons s.toV ρ))))) =
        st.respSessions.any fun r => (s.pKeys == r.pKeys) && !(r.senderHon && !r.revealed) := by
      congr 1; funext r
      rw [ePartnerKeysEq_eval _ _ _ s.pKeys r.pKeys
        (by simp [isPKeys, wkE_eval, Expr.eval, Env.get, ActiveInitSess.toV])
        (by simp [rsPKeys, Expr.eval, Env.get, ActiveRespSess.toV])]
      rfl
    rw [hRS, hCorr, List.take_of_length_le (by simpa using hLenR), list_any_map, hRespEq]
    simp only [isTested, isRev, Expr.eval, Env.get, ActiveInitSess.toV, Bool.and_assoc]
  · congr 1
    rw [hR, List.take_of_length_le (by simpa using hLenR), list_any_map]
    congr 1; funext r
    rw [wkE_eval, hSt]
    have hIS : (stInitSess (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
        (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons r.toV ρ)) =
        st.sessions.map ActiveInitSess.toV := by
      simp [stInitSess, stSess, Expr.eval, Env.get, ActiveCoreState.toV]
    have hHasPart :
        (((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)).any fun sV =>
          (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval
            (.cons sV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons r.toV ρ)))) =
        st.sessions.any fun s => s.pKeys == r.pKeys := by
      rw [List.take_of_length_le (by simpa using hLenI), list_any_map]
      congr 1; funext s
      exact ePartnerKeysEq_eval _ _ _ s.pKeys r.pKeys
        (by simp [isPKeys, Expr.eval, Env.get, ActiveInitSess.toV])
        (by simp [rsPKeys, wkE_eval, Expr.eval, Env.get, ActiveRespSess.toV])
    simp only [hIS]
    simp only [hHasPart]
    simp only [rsTested, rsRev, rsSenderHon, Expr.eval, Env.get, ActiveRespSess.toV, Bool.and_assoc]
    congr 1; congr 1; congr 1; congr 1
    cases st.sessions.any fun s => s.pKeys == r.pKeys with
    | true =>
        simp only [↓reduceIte]
        congr 1
        rw [List.take_of_length_le (by simpa using hLenI), list_any_map]
        congr 1; funext s
        rw [ePartnerKeysEq_eval _ _ _ s.pKeys r.pKeys
          (by simp [isPKeys, Expr.eval, Env.get, ActiveInitSess.toV])
          (by simp [rsPKeys, wkE_eval, Expr.eval, Env.get])]
        congr 1; congr 1; congr 1
        cases useRo
        · rfl
        · have hP1 : ∀ rV : (respSessT S).denote,
              (stPrins (wkE (.var .zero : Expr pqAtomicOps _ (hndlStateT S)))).eval
                (.cons s.toV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons rV ρ))) =
              st.principals.map fun p => (p.1, p.2.toV) := fun _ => by
            simp [stPrins, stKeys, wkE_eval, Expr.eval, Env.get, ActiveCoreState.toV]
          have hS1 : ∀ rV : (respSessT S).denote,
              (stSpks (wkE (.var .zero : Expr pqAtomicOps _ (hndlStateT S)))).eval
                (.cons s.toV (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons rV ρ))) =
              st.spkBundles.map fun p => (p.1, p.2.toV) := fun _ => by
            simp [stSpks, stKeys, wkE_eval, Expr.eval, Env.get, ActiveCoreState.toV]
          simp only [↓reduceIte, Expr.eval, eOr_eval,
            eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals (hP1 _) hLenP,
            eIsSpkRevealed_eval (activeMSpk S b) _ _ _ st.spkBundles (hS1 _) hLenS,
            Bool.or_assoc]
          rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases useRo
        · rfl
        · have hP2 : ∀ rV : (respSessT S).denote,
              (stPrins (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
                (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons rV ρ)) =
              st.principals.map fun p => (p.1, p.2.toV) := fun _ => by
            simp [stPrins, stKeys, Expr.eval, Env.get, ActiveCoreState.toV]
          have hS2 : ∀ rV : (respSessT S).denote,
              (stSpks (.var .zero : Expr pqAtomicOps _ (hndlStateT S))).eval
                (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons rV ρ)) =
              st.spkBundles.map fun p => (p.1, p.2.toV) := fun _ => by
            simp [stSpks, stKeys, Expr.eval, Env.get, ActiveCoreState.toV]
          simp only [↓reduceIte, Expr.eval,
            eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals (hP2 _) hLenP,
            eIsSpkRevealed_eval (activeMSpk S b) _ _ _ st.spkBundles (hS2 _) hLenS]
          rfl

private theorem eAllTestedClean_eval {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (hybridCheck : Bool) (stE : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ)
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal : Nat)
    (hSt : stE.eval ρ = st.toV bStar sStar chalIn onCnt remChal)
    (hLenP : st.principals.length ≤ activeMId S b)
    (hLenS : st.spkBundles.length ≤ activeMSpk S b)
    (hLenI : st.sessions.length ≤ activeMSend S b)
    (hLenR : st.respSessions.length ≤ activeMRecv S b) :
    (eAllTestedClean S b hybridCheck stE).eval ρ = activeAllTestedClean hybridCheck st := by
  cases hybridCheck
  · simp only [eAllTestedClean, activeAllTestedClean, Bool.false_eq_true, ↓reduceIte]
    exact eAllTestedCleanMode_eval false stE ρ st bStar sStar chalIn onCnt remChal hSt
      hLenP hLenS hLenI hLenR
  · simp only [eAllTestedClean, activeAllTestedClean, ↓reduceIte, Expr.eval]
    rw [eAllTestedCleanMode_eval true stE ρ st bStar sStar chalIn onCnt remChal hSt
          hLenP hLenS hLenI hLenR,
        eAllTestedCleanMode_eval false stE ρ st bStar sStar chalIn onCnt remChal hSt
          hLenP hLenS hLenI hLenR]

/-! ## §3. Polymorphic `StateT σ ProbComp` Simulation of `ActiveProgs` Computations -/

/-- Lift `primBaseImpl P` to `StateT σ ProbComp` and pair with a stateful challenger `cImpl`. -/
@[expose] def chalFullImpl {ιC : Type} {SC : OracleSpec ιC} {σ : Type} (P : Primitives)
    (cImpl : QueryImpl SC (StateT σ ProbComp)) :
    QueryImpl (PrimBaseSpec + SC) (StateT σ ProbComp) :=
  (primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl

private theorem sim_unif_stateT {C : ChallengerOracle} {σ α : Type} (P : Primitives)
    (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (mx : ProbComp α) (s : σ) :
    (simulateQ (chalFullImpl P cImpl)
      (simulateQ (fun n => (pqAuthChalIface C).fwdU n) mx)).run s =
    (mx >>= fun a => pure (a, s)) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [StateT.run_pure]
  | query_bind n k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      change (((chalFullImpl P cImpl) (.inl (.inl n))).run s >>= fun p =>
        (simulateQ (chalFullImpl P cImpl)
          (simulateQ (fun n => (pqAuthChalIface C).fwdU n) (k p.1))).run p.2) =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u =>
          k u >>= fun a => pure (a, s))
      have hq : ((chalFullImpl P cImpl) (.inl (.inl n))).run s =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s)) :=
        rfl
      rw [hq, bind_assoc]
      congr 1; funext u
      rw [pure_bind]
      exact ih u

private theorem sim_sampBool {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampBool.eval ρ)).run s =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b, s)) :=
  sim_unif_stateT P cImpl ($ᵗ Bool) s

private theorem sim_sampIndex {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (N : Nat)
    (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampIndex N).eval ρ)).run s =
      (sampleIndex N >>= fun x => pure (x, s)) :=
  sim_unif_stateT P cImpl (sampleIndex N) s

private theorem sim_sampBytes32 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampBytes32.eval ρ)).run s =
      (sampleBytes32 >>= fun bs => pure (bs, s)) := by
  simp only [sampBytes32, bindV, hv, pqOp, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, pqAtomicOps, AtomicPureOp.eval, Iface.liftP]
  rw [sim_unif_stateT P cImpl]
  simp only [sampleBytes32, bind_map_left, bind_assoc, pure_bind]
  rfl

private theorem sim_sampRandom64 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampRandom64.eval ρ)).run s =
      (sampleRandom64 >>= fun bs => pure (bs, s)) := by
  simp only [sampRandom64, bindV, hv, pqOp, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, pqAtomicOps, AtomicPureOp.eval,
    Env.get, HExt.wk]
  rw [sim_sampBytes32 P cImpl]
  simp only [sampleRandom64, bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun b1 => ?_)
  rw [sim_sampBytes32 P cImpl]
  simp only [bind_assoc, pure_bind]

private theorem sim_sampDRKey96 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampDRKey96.eval ρ)).run s =
      (sampleDRKey96 >>= fun dk => pure (drKeyV dk, s)) := by
  simp only [sampDRKey96, bindV, hv, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, Env.get, HExt.wk]
  rw [sim_sampBytes32 P cImpl]
  simp only [sampleDRKey96, bind_assoc, pure_bind, drKeyV]
  refine congrArg (sampleBytes32 >>= ·) (funext fun b1 => ?_)
  rw [sim_sampBytes32 P cImpl]
  simp only [bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun b2 => ?_)
  rw [sim_sampBytes32 P cImpl]
  simp only [bind_assoc, pure_bind]

private theorem sim_qPrim {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (g : PTag) (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((qPrim g e).eval ρ)).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (g.dec (e.eval ρ) r, s)) := by
  simp only [qPrim, Comp.eval, map_eq_bind_pure_comp, Function.comp_def]
  change ((((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl) (.inl (.inr (g.enc (e.eval ρ))))).run s >>=
    fun p => pure (g.dec (e.eval ρ) p.1, p.2)) = _
  have hq : (((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl) (.inl (.inr (g.enc (e.eval ρ))))).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (r, s)) := rfl
  rw [hq, bind_assoc]
  simp only [pure_bind]

private theorem sim_deriveRealHkdfC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32)))
    (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((deriveRealHkdfC dh1 dh2 dh3 ss dh4?).eval ρ)).run s =
      pure (drKeyV (P.hkdfDerive96 (buildSecrets (ρ.get (hExt.wk dh1)) (ρ.get (hExt.wk dh2))
        (ρ.get (hExt.wk dh3)) (ρ.get (hExt.wk dh4?)) (ρ.get (hExt.wk ss)))), s) := by
  simp only [deriveRealHkdfC, caseOptV, hv, Comp.eval, Expr.eval]
  cases h4 : ρ.get (hExt.wk dh4?) with
  | none =>
      rw [sim_qPrim P cImpl]
      simp [primImpl, PTag.enc, PTag.dec, eBuildSecrets3_eval, Expr.eval]
  | some d4 =>
      dsimp only
      rw [sim_qPrim P cImpl]
      simp [primImpl, PTag.enc, PTag.dec, eBuildSecrets4_eval, Expr.eval, Env.get, HExt.wk]

private theorem sim_sampBool_kem {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl kemCcaSpec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampBool (C := kemCcaOracle) : Comp pqAtomicOps pqKemCcaIface Γ .bool).eval ρ)).run s =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b, s)) :=
  sim_sampBool (C := kemCcaOracle) P cImpl ρ s

private theorem sim_sampIndex_kem {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl kemCcaSpec (StateT σ ProbComp)) (N : Nat) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampIndex (C := kemCcaOracle) N : Comp pqAtomicOps pqKemCcaIface Γ .nat).eval ρ)).run s =
      (sampleIndex N >>= fun x => pure (x, s)) :=
  sim_sampIndex (C := kemCcaOracle) P cImpl N ρ s

private theorem sim_sampBytes32_kem {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl kemCcaSpec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampBytes32 (C := kemCcaOracle) : Comp pqAtomicOps pqKemCcaIface Γ (PB 32)).eval ρ)).run s =
      (sampleBytes32 >>= fun bs => pure (bs, s)) :=
  sim_sampBytes32 (C := kemCcaOracle) P cImpl ρ s

private theorem sim_qPrim_kem {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl kemCcaSpec (StateT σ ProbComp))
    (g : PTag) (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((qPrim (C := kemCcaOracle) g e : Comp pqAtomicOps pqKemCcaIface Γ g.cod).eval ρ)).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (g.dec (e.eval ρ) r, s)) :=
  sim_qPrim (C := kemCcaOracle) P cImpl g e ρ s

private theorem sim_deriveRealHkdfC_kem {σ : Type} {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl kemCcaSpec (StateT σ ProbComp))
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl)
      ((deriveRealHkdfC (C := kemCcaOracle) dh1 dh2 dh3 ss dh4? : Comp pqAtomicOps pqKemCcaIface Γ drKeyT).eval ρ)).run s =
      pure (drKeyV (P.hkdfDerive96 (buildSecrets (ρ.get (hExt.wk dh1)) (ρ.get (hExt.wk dh2))
        (ρ.get (hExt.wk dh3)) (ρ.get (hExt.wk dh4?)) (ρ.get (hExt.wk ss)))), s) :=
  sim_deriveRealHkdfC (C := kemCcaOracle) P cImpl dh1 dh2 dh3 ss dh4? ρ s

private theorem sim_sampBool_prf {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampBool (C := hkdfPrfOracle) : Comp pqAtomicOps pqHkdfPrfIface Γ .bool).eval ρ)).run s =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b, s)) :=
  sim_sampBool (C := hkdfPrfOracle) P cImpl ρ s

private theorem sim_sampIndex_prf {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp)) (N : Nat) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampIndex (C := hkdfPrfOracle) N : Comp pqAtomicOps pqHkdfPrfIface Γ .nat).eval ρ)).run s =
      (sampleIndex N >>= fun x => pure (x, s)) :=
  sim_sampIndex (C := hkdfPrfOracle) P cImpl N ρ s

private theorem sim_sampBytes32_prf {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampBytes32 (C := hkdfPrfOracle) : Comp pqAtomicOps pqHkdfPrfIface Γ (PB 32)).eval ρ)).run s =
      (sampleBytes32 >>= fun bs => pure (bs, s)) :=
  sim_sampBytes32 (C := hkdfPrfOracle) P cImpl ρ s

private theorem sim_sampDRKey96_prf {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampDRKey96 (C := hkdfPrfOracle) : Comp pqAtomicOps pqHkdfPrfIface Γ drKeyT).eval ρ)).run s =
      (sampleDRKey96 >>= fun dk => pure (drKeyV dk, s)) :=
  sim_sampDRKey96 (C := hkdfPrfOracle) P cImpl ρ s

private theorem sim_qPrim_prf {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp))
    (g : PTag) (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((qPrim (C := hkdfPrfOracle) g e : Comp pqAtomicOps pqHkdfPrfIface Γ g.cod).eval ρ)).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (g.dec (e.eval ρ) r, s)) :=
  sim_qPrim (C := hkdfPrfOracle) P cImpl g e ρ s

private theorem sim_deriveRealHkdfC_prf {σ : Type} {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl hkdfPrfSpec (StateT σ ProbComp))
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl)
      ((deriveRealHkdfC (C := hkdfPrfOracle) dh1 dh2 dh3 ss dh4? : Comp pqAtomicOps pqHkdfPrfIface Γ drKeyT).eval ρ)).run s =
      pure (drKeyV (P.hkdfDerive96 (buildSecrets (ρ.get (hExt.wk dh1)) (ρ.get (hExt.wk dh2))
        (ρ.get (hExt.wk dh3)) (ρ.get (hExt.wk dh4?)) (ρ.get (hExt.wk ss)))), s) :=
  sim_deriveRealHkdfC (C := hkdfPrfOracle) P cImpl dh1 dh2 dh3 ss dh4? ρ s

/-- Clean Lean-level eager generation of `M_send` normal KEM slots for public key `pqPk`. -/
@[expose] def genNormalSlotsLean (P : Primitives) (M_send : Nat) (pqPk : Bytes) :
    ProbComp (List ActiveKemSlot) :=
  let rec go : Nat → Nat → List ActiveKemSlot → ProbComp (List ActiveKemSlot)
    | 0, _, acc => pure acc
    | k + 1, idx, acc => do
        let coins ← sampleBytes32
        let randSs ← sampleBytes32
        match P.kemEncaps pqPk coins with
        | none => go k (idx + 1) acc
        | some (ss0, ct) => go k (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc)
  go M_send 0 []

/-- Clean Lean-level eager generation of `M_send` challenge KEM slots for `pkStar`, embedding
`(ctStar, ssStar, ssStar)` at `sIdx = sStar`. -/
@[expose] def genChalSlotsLean (P : Primitives) (M_send : Nat)
    (pkStar ctStar ssStar : Bytes) (sStar : Nat) : ProbComp (List ActiveKemSlot) :=
  let rec go : Nat → Nat → List ActiveKemSlot → ProbComp (List ActiveKemSlot)
    | 0, _, acc => pure acc
    | k + 1, idx, acc =>
        if idx = sStar then
          go k (idx + 1) (⟨idx, ctStar, ssStar, ssStar⟩ :: acc)
        else do
          let coins ← sampleBytes32
          let randSs ← sampleBytes32
          match P.kemEncaps pkStar coins with
          | none => go k (idx + 1) acc
          | some (ss0, ct) => go k (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc)
  go M_send 0 []

private theorem genNormalSlotsLean_length_le {P : Primitives} {M_send : Nat} {pqPk : Bytes}
    {slots : List ActiveKemSlot} (hs : slots ∈ support (genNormalSlotsLean P M_send pqPk)) :
    slots.length ≤ M_send := by
  have hGo : ∀ (k idx : Nat) (acc out : List ActiveKemSlot),
      out ∈ support (genNormalSlotsLean.go P pqPk k idx acc) → out.length ≤ acc.length + k := by
    intro k
    induction k with
    | zero =>
        intro idx acc out h
        simp only [genNormalSlotsLean.go, mem_support_pure_iff] at h
        subst h; simp
    | succ k ih =>
        intro idx acc out h
        simp only [genNormalSlotsLean.go, mem_support_bind_iff] at h
        rcases h with ⟨coins, _, randSs, _, h⟩
        cases hEnc : P.kemEncaps pqPk coins with
        | none => rw [hEnc] at h; have := ih (idx + 1) acc out h; omega
        | some p => rw [hEnc] at h; have := ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc) out h
                    simp at this; omega
  simpa using hGo M_send 0 [] slots hs

private theorem genChalSlotsLean_length_le {P : Primitives} {M_send sStar : Nat}
    {pkStar ctStar ssStar : Bytes} {slots : List ActiveKemSlot}
    (hs : slots ∈ support (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)) :
    slots.length ≤ M_send := by
  have hGo : ∀ (k idx : Nat) (acc out : List ActiveKemSlot),
      out ∈ support (genChalSlotsLean.go P pkStar ctStar ssStar sStar k idx acc) →
        out.length ≤ acc.length + k := by
    intro k
    induction k with
    | zero =>
        intro idx acc out h
        simp only [genChalSlotsLean.go, mem_support_pure_iff] at h
        subst h; simp
    | succ k ih =>
        intro idx acc out h
        simp only [genChalSlotsLean.go] at h
        by_cases hEq : idx = sStar
        · simp only [hEq, ↓reduceIte] at h
          have := ih (sStar + 1) (⟨sStar, ctStar, ssStar, ssStar⟩ :: acc) out h
          simp at this; omega
        · simp only [hEq, ↓reduceIte, mem_support_bind_iff] at h
          rcases h with ⟨coins, _, randSs, _, h⟩
          cases hEnc : P.kemEncaps pkStar coins with
          | none => rw [hEnc] at h; have := ih (idx + 1) acc out h; omega
          | some p => rw [hEnc] at h; have := ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc) out h
                      simp at this; omega
  simpa using hGo M_send 0 [] slots hs

theorem genNormalSlotsLean_support {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {M_send : Nat} {pqPk : Bytes} (hPk : pqPk.length = kyberPkLen)
    {slots : List ActiveKemSlot} (hs : slots ∈ support (genNormalSlotsLean P M_send pqPk)) :
    slots.length = M_send ∧
    (∀ sl ∈ slots, sl.sIdx < M_send ∧ sl.ct.length = kyberCtLen ∧
      sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
    (∀ i < M_send, ∃ sl ∈ slots, sl.sIdx = i) ∧
    (slots.map (·.sIdx)).Nodup := by
  have hGo : ∀ (k idx : Nat) (acc out : List ActiveKemSlot),
      (∀ sl ∈ acc, sl.sIdx < idx ∧ sl.ct.length = kyberCtLen ∧
        sl.ss0.length = 32 ∧ sl.randSs.length = 32) →
      (∀ i < idx, ∃ sl ∈ acc, sl.sIdx = i) →
      (acc.map (·.sIdx)).Nodup → acc.length = idx →
      out ∈ support (genNormalSlotsLean.go P pqPk k idx acc) →
      out.length = idx + k ∧
      (∀ sl ∈ out, sl.sIdx < idx + k ∧ sl.ct.length = kyberCtLen ∧
        sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
      (∀ i < idx + k, ∃ sl ∈ out, sl.sIdx = i) ∧
      (out.map (·.sIdx)).Nodup := by
    intro k
    induction k with
    | zero =>
        intro idx acc out h1 h2 h3 h4 hout
        simp only [genNormalSlotsLean.go, mem_support_pure_iff] at hout
        subst hout; exact ⟨h4, h1, h2, h3⟩
    | succ k ih =>
        intro idx acc out h1 h2 h3 h4 hout
        simp only [genNormalSlotsLean.go, mem_support_bind_iff] at hout
        rcases hout with ⟨coins, hCoins, randSs, hRand, hout⟩
        have hCLen := length_of_mem_support_sampleBytes32 hCoins
        have hRLen := length_of_mem_support_sampleBytes32 hRand
        have hIsSome := hP.kemEncaps_isSome pqPk coins hPk hCLen
        cases hEnc : P.kemEncaps pqPk coins with
        | none => simp [hEnc] at hIsSome
        | some p =>
            rcases p with ⟨ss0, ct⟩; rw [hEnc] at hout
            have hLens := hP.kemEncaps_len pqPk coins ss0 ct hEnc
            have hNotMem : idx ∉ acc.map (·.sIdx) := by
              intro hm; rcases List.mem_map.mp hm with ⟨sl, hsl, hEq⟩
              have := (h1 sl hsl).1; omega
            have hRes := ih (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) out
              (fun sl hsl => by
                rcases List.mem_cons.mp hsl with rfl | hsl'
                · exact ⟨Nat.lt_succ_self _, hLens.2, hLens.1, hRLen⟩
                · have h := h1 sl hsl'; exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩)
              (fun i hi => by
                by_cases hEq : i = idx
                · exact ⟨⟨idx, ct, ss0, randSs⟩, List.mem_cons_self, hEq.symm⟩
                · obtain ⟨sl, hsl, he⟩ := h2 i (by omega)
                  exact ⟨sl, List.mem_cons_of_mem _ hsl, he⟩)
              (List.nodup_cons.mpr ⟨hNotMem, h3⟩) (by simp [h4]) hout
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
  simpa using hGo M_send 0 [] slots (fun _ h => nomatch h) (fun _ h => by omega) List.nodup_nil rfl hs

theorem genChalSlotsLean_support {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {M_send sStar : Nat} {pkStar ctStar ssStar : Bytes}
    (hPk : pkStar.length = kyberPkLen) (hCt : ctStar.length = kyberCtLen) (hSs : ssStar.length = 32)
    {slots : List ActiveKemSlot}
    (hs : slots ∈ support (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)) :
    slots.length = M_send ∧
    (∀ sl ∈ slots, sl.sIdx < M_send ∧ sl.ct.length = kyberCtLen ∧
      sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
    (∀ i < M_send, ∃ sl ∈ slots, sl.sIdx = i) ∧
    (slots.map (·.sIdx)).Nodup ∧
    (sStar < M_send → ⟨sStar, ctStar, ssStar, ssStar⟩ ∈ slots) := by
  have hGo : ∀ (k idx : Nat) (acc out : List ActiveKemSlot),
      (∀ sl ∈ acc, sl.sIdx < idx ∧ sl.ct.length = kyberCtLen ∧
        sl.ss0.length = 32 ∧ sl.randSs.length = 32) →
      (∀ i < idx, ∃ sl ∈ acc, sl.sIdx = i) →
      (acc.map (·.sIdx)).Nodup → acc.length = idx →
      (sStar < idx → ⟨sStar, ctStar, ssStar, ssStar⟩ ∈ acc) →
      out ∈ support (genChalSlotsLean.go P pkStar ctStar ssStar sStar k idx acc) →
      out.length = idx + k ∧
      (∀ sl ∈ out, sl.sIdx < idx + k ∧ sl.ct.length = kyberCtLen ∧
        sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
      (∀ i < idx + k, ∃ sl ∈ out, sl.sIdx = i) ∧
      (out.map (·.sIdx)).Nodup ∧
      (sStar < idx + k → ⟨sStar, ctStar, ssStar, ssStar⟩ ∈ out) := by
    intro k
    induction k with
    | zero =>
        intro idx acc out h1 h2 h3 h4 h5 hout
        simp only [genChalSlotsLean.go, mem_support_pure_iff] at hout
        subst hout; exact ⟨h4, h1, h2, h3, h5⟩
    | succ k ih =>
        intro idx acc out h1 h2 h3 h4 h5 hout
        simp only [genChalSlotsLean.go] at hout
        have hNotMem : idx ∉ acc.map (·.sIdx) := by
          intro hm; rcases List.mem_map.mp hm with ⟨sl, hsl, hEq⟩
          have := (h1 sl hsl).1; omega
        by_cases hEqS : idx = sStar
        · simp only [hEqS, ↓reduceIte] at hout
          have hRes := ih (sStar + 1) (⟨sStar, ctStar, ssStar, ssStar⟩ :: acc) out
            (fun sl hsl => by
              rcases List.mem_cons.mp hsl with rfl | hsl'
              · exact ⟨Nat.lt_succ_self _, hCt, hSs, hSs⟩
              · have h := h1 sl hsl'; exact ⟨by omega, h.2⟩)
            (fun i hi => by
              by_cases hEq : i = sStar
              · exact ⟨⟨sStar, ctStar, ssStar, ssStar⟩, List.mem_cons_self, hEq.symm⟩
              · obtain ⟨sl, hsl, he⟩ := h2 i (by omega)
                exact ⟨sl, List.mem_cons_of_mem _ hsl, he⟩)
            (List.nodup_cons.mpr ⟨by simpa [hEqS] using hNotMem, h3⟩) (by simp [h4, hEqS])
            (fun _ => List.mem_cons_self) hout
          simpa [hEqS, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
        · simp only [hEqS, ↓reduceIte, mem_support_bind_iff] at hout
          rcases hout with ⟨coins, hCoins, randSs, hRand, hout⟩
          have hCLen := length_of_mem_support_sampleBytes32 hCoins
          have hRLen := length_of_mem_support_sampleBytes32 hRand
          have hIsSome := hP.kemEncaps_isSome pkStar coins hPk hCLen
          cases hEnc : P.kemEncaps pkStar coins with
          | none => simp [hEnc] at hIsSome
          | some p =>
              rcases p with ⟨ss0, ct⟩; rw [hEnc] at hout
              have hLens := hP.kemEncaps_len pkStar coins ss0 ct hEnc
              have hRes := ih (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) out
                (fun sl hsl => by
                  rcases List.mem_cons.mp hsl with rfl | hsl'
                  · exact ⟨Nat.lt_succ_self _, hLens.2, hLens.1, hRLen⟩
                  · have h := h1 sl hsl'; exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩)
                (fun i hi => by
                  by_cases hEq : i = idx
                  · exact ⟨⟨idx, ct, ss0, randSs⟩, List.mem_cons_self, hEq.symm⟩
                  · obtain ⟨sl, hsl, he⟩ := h2 i (by omega)
                    exact ⟨sl, List.mem_cons_of_mem _ hsl, he⟩)
                (List.nodup_cons.mpr ⟨hNotMem, h3⟩) (by simp [h4])
                (fun hsLt => List.mem_cons_of_mem _ (h5 (by omega))) hout
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
  simpa using hGo M_send 0 [] slots (fun _ h => nomatch h) (fun _ h => by omega) List.nodup_nil rfl
    (fun h => by omega) hs

private theorem sim_genNormalSlotsC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (M_send : Nat) (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((genNormalSlotsC M_send pqPk).eval ρ)).run s =
      (genNormalSlotsLean P M_send (ρ.get (hExt.wk pqPk)) >>= fun slots =>
        pure (slots.map ActiveKemSlot.toV, s)) := by
  let body : Comp pqAtomicOps (pqAuthChalIface C) (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) :=
    let acc : Var (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) := .zero
    bindV sampBytes32 fun coins =>
    bindV sampBytes32 fun randSs =>
    bindV (qPrim .kemEncaps (.pair (hv pqPk) (hv coins))) fun enc? =>
    let nextIdx := Expr.add (.fst (hv acc)) (.nat 1)
    caseOptV (hv enc?)
      (.ret (.pair nextIdx (.snd (hv acc)))) fun p =>
      .ret (.pair (wkE nextIdx)
        (.cons (.pair (.fst (hv acc))
          (.pair (.snd (hv p)) (.pair (.fst (hv p)) (hv randSs))))
          (.snd (hv acc))))
  have hIter : ∀ (k idx : Nat) (acc : List ActiveKemSlot) (s₀ : σ),
      (simulateQ (chalFullImpl P cImpl)
        (ReductionDsl.iterM (fun a => body.eval (.cons a ρ))
          k (idx, acc.map ActiveKemSlot.toV))).run s₀ =
      (genNormalSlotsLean.go P (ρ.get (hExt.wk pqPk)) k idx acc >>= fun slots =>
        pure ((idx + k, slots.map ActiveKemSlot.toV), s₀)) := by
    intro k
    induction k with
    | zero => intro idx acc s₀; simp [ReductionDsl.iterM, genNormalSlotsLean.go, StateT.run_pure]
    | succ k ih =>
        intro idx acc s₀
        rw [ReductionDsl.iterM, genNormalSlotsLean.go, simulateQ_bind, StateT.run_bind]
        have hStep : (simulateQ (chalFullImpl P cImpl) (body.eval (.cons (idx, acc.map ActiveKemSlot.toV) ρ))).run s₀ =
            (do
              let coins ← sampleBytes32
              let randSs ← sampleBytes32
              match P.kemEncaps (ρ.get (hExt.wk pqPk)) coins with
              | none => pure ((idx + 1, acc.map ActiveKemSlot.toV), s₀)
              | some (ss0, ct) => pure ((idx + 1, (⟨idx, ct, ss0, randSs⟩ :: acc).map ActiveKemSlot.toV), s₀)) := by
          simp only [body, bindV, caseOptV, Comp.eval, simulateQ_bind, StateT.run_bind]
          rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
          congr 1; funext coins
          rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
          congr 1; funext randSs
          rw [sim_qPrim P cImpl]
          simp only [primImpl, PTag.enc, PTag.dec, hv, Expr.eval, Env.get, HExt.wk, pure_bind]
          cases P.kemEncaps (ρ.get (hExt.wk pqPk)) coins with
          | none => simp [simulateQ_pure, StateT.run_pure]
          | some p => simp [Expr.eval, Env.get, wkE_eval, ActiveKemSlot.toV,
              simulateQ_pure, StateT.run_pure]
        rw [hStep]
        simp only [bind_assoc]
        congr 1; funext coins
        congr 1; funext randSs
        cases P.kemEncaps (ρ.get (hExt.wk pqPk)) coins with
        | none =>
            rw [pure_bind]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (idx + 1) acc s₀
        | some p =>
            rw [pure_bind]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              using ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc) s₀
  simp only [genNormalSlotsC, bindV, Comp.eval, Expr.eval, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, hv, Env.get, HExt.wk]
  change ((simulateQ (chalFullImpl P cImpl)
      (ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) M_send (0, [].map ActiveKemSlot.toV))).run s >>= _) = _
  rw [hIter M_send 0 [] s]
  simp only [genNormalSlotsLean, bind_assoc, pure_bind]

private theorem sim_genChalSlotsC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (M_send : Nat) (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32))
    (sStar : Var Γ₀ .nat) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((genChalSlotsC M_send pkStar ctStar ssStar sStar).eval ρ)).run s =
      (genChalSlotsLean P M_send (ρ.get (hExt.wk pkStar)) (ρ.get (hExt.wk ctStar))
        (ρ.get (hExt.wk ssStar)) (ρ.get (hExt.wk sStar)) >>= fun slots =>
          pure (slots.map ActiveKemSlot.toV, s)) := by
  let body : Comp pqAtomicOps (pqAuthChalIface C) (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) :=
    let acc : Var (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) := .zero
    let nextIdx := Expr.add (.fst (hv acc)) (.nat 1)
    .ite (.eqN (.fst (hv acc)) (hv sStar))
      (.ret (.pair nextIdx
        (.cons (.pair (.fst (hv acc))
          (.pair (hv ctStar) (.pair (hv ssStar) (hv ssStar))))
          (.snd (hv acc)))))
      (bindV sampBytes32 fun coins =>
       bindV sampBytes32 fun randSs =>
       bindV (qPrim .kemEncaps (.pair (hv pkStar) (hv coins))) fun enc? =>
       caseOptV (hv enc?)
         (.ret (.pair (.add (.fst (hv acc)) (.nat 1)) (.snd (hv acc)))) fun p =>
         .ret (.pair (.add (.fst (hv acc)) (.nat 1))
           (.cons (.pair (.fst (hv acc))
             (.pair (.snd (hv p)) (.pair (.fst (hv p)) (hv randSs))))
             (.snd (hv acc)))))
  have hIter : ∀ (k idx : Nat) (acc : List ActiveKemSlot) (s₀ : σ),
      (simulateQ (chalFullImpl P cImpl)
        (ReductionDsl.iterM (fun a => body.eval (.cons a ρ))
          k (idx, acc.map ActiveKemSlot.toV))).run s₀ =
      (genChalSlotsLean.go P (ρ.get (hExt.wk pkStar)) (ρ.get (hExt.wk ctStar))
        (ρ.get (hExt.wk ssStar)) (ρ.get (hExt.wk sStar)) k idx acc >>= fun slots =>
          pure ((idx + k, slots.map ActiveKemSlot.toV), s₀)) := by
    intro k
    induction k with
    | zero => intro idx acc s₀; simp [ReductionDsl.iterM, genChalSlotsLean.go, StateT.run_pure]
    | succ k ih =>
        intro idx acc s₀
        rw [ReductionDsl.iterM, genChalSlotsLean.go, simulateQ_bind, StateT.run_bind]
        by_cases hEq : idx = ρ.get (hExt.wk sStar)
        · have hStep : (simulateQ (chalFullImpl P cImpl) (body.eval (.cons (idx, acc.map ActiveKemSlot.toV) ρ))).run s₀ =
              pure ((idx + 1, (⟨idx, ρ.get (hExt.wk ctStar), ρ.get (hExt.wk ssStar),
                ρ.get (hExt.wk ssStar)⟩ :: acc).map ActiveKemSlot.toV), s₀) := by
            simp only [body, Comp.eval, Expr.eval, hv, Env.get, HExt.wk, hEq, decide_true,
              ↓reduceIte, ActiveKemSlot.toV, List.map_cons, simulateQ_pure, StateT.run_pure]
          rw [hStep, pure_bind]
          simp only [hEq, ↓reduceIte]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih (ρ.get (hExt.wk sStar) + 1)
              (⟨ρ.get (hExt.wk sStar), ρ.get (hExt.wk ctStar), ρ.get (hExt.wk ssStar),
                ρ.get (hExt.wk ssStar)⟩ :: acc) s₀
        · have hStep : (simulateQ (chalFullImpl P cImpl) (body.eval (.cons (idx, acc.map ActiveKemSlot.toV) ρ))).run s₀ =
              (do
                let coins ← sampleBytes32
                let randSs ← sampleBytes32
                match P.kemEncaps (ρ.get (hExt.wk pkStar)) coins with
                | none => pure ((idx + 1, acc.map ActiveKemSlot.toV), s₀)
                | some (ss0, ct) => pure ((idx + 1, (⟨idx, ct, ss0, randSs⟩ :: acc).map ActiveKemSlot.toV), s₀)) := by
            simp only [body, Comp.eval, Expr.eval, hv, Env.get, HExt.wk, hEq, decide_false,
              Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, simulateQ_bind, StateT.run_bind]
            rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
            congr 1; funext coins
            rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
            congr 1; funext randSs
            rw [sim_qPrim P cImpl]
            simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
            cases P.kemEncaps (ρ.get (hExt.wk pkStar)) coins with
            | none => simp [simulateQ_pure, StateT.run_pure]
            | some p => simp [ActiveKemSlot.toV, simulateQ_pure, StateT.run_pure]
          rw [hStep]
          simp only [hEq, ↓reduceIte, bind_assoc]
          congr 1; funext coins
          congr 1; funext randSs
          cases P.kemEncaps (ρ.get (hExt.wk pkStar)) coins with
          | none =>
              rw [pure_bind]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (idx + 1) acc s₀
          | some p =>
              rw [pure_bind]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                using ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc) s₀
  simp only [genChalSlotsC, bindV, Comp.eval, Expr.eval, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, hv, Env.get, HExt.wk]
  change ((simulateQ (chalFullImpl P cImpl)
      (ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) M_send (0, [].map ActiveKemSlot.toV))).run s >>= _) = _
  rw [hIter M_send 0 [] s]
  simp only [genChalSlotsLean, bind_assoc, pure_bind]

/-! ## §4. Clean Lean-Level Challenger Handlers & `CoreCapInv` -/

/-- Shared clean Lean-level `initiate` core parameterized by a `kdfPlug` over `StateT σ ProbComp`. -/
@[expose] def activeInitiateCore {S : Setup} {σ : Type} (P : Primitives) (isOpk : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (st : ActiveCoreState S) :
    StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) := do
  let opkModeOk := if isOpk then bu.opkB?.isSome else bu.opkB?.isNone
  let lenOk :=
    (bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == kyberPkLen) &&
    match bu.opkB? with | none => true | some (_, opk) => opk.length == 32
  if !(opkModeOk && lenOk && !st.sessions.any fun s => s.sid == sid) then
    return (.noneResp, st)
  let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val
    | return (.noneResp, st)
  let ikBP8 := P.pow8 bu.ikB
  let spkBP8 := P.pow8 bu.spkB
  let opkBP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk
  if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
      ikBP8 spkBP8 opkBP8? then
    return (.noneResp, st)
  let sigPkB := activeResolveSigPk st.principals bu.ikB ikBP8
  if !(P.sigVerify sigPkB (encodeEC bu.spkB) bu.spkSig &&
       P.sigVerify sigPkB (encodeKEM bu.pqspkB) bu.pqspkSig) then
    return (.noneResp, st)
  let ekASk ← StateT.lift sampleBytes32
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
  let dh2 := P.x25519 ekASk bu.ikB
  let dh3 := P.x25519 ekASk bu.spkB
  let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
  let some (kemCt, drKeyReal, prfCache') ← kdfPlug st bu dh1 dh2 dh3 dh4?
    | return (.noneResp, st)
  let pKeys : ActivePKeys :=
    { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8, peerOpkP8? := opkBP8?,
      ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
  let drKeyRand ← StateT.lift (match st.respSessions.find? fun r => pKeys == r.pKeys with
    | none => sampleDRKey96
    | some r => pure r.drKeyRand)
  let fresh := activeIsHonestUncorrupted st.principals ikBP8
  let (spkHon, opkHon, pqspkHon) :=
    activeCheckBundleProv st.principals st.spkBundles st.opkEntries ikBP8 spkBP8 opkBP8? bu.pqspkB
  let sess : ActiveInitSess S :=
    { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
      pKeys, ekASk, drKeyReal, drKeyRand }
  let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prfCache' }
  let hdr : HandshakeHdr :=
    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
      opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
  match activeFindHonestPrin st.principals ikBP8 with
  | none => return (.initUnfreshResp drKeyReal hdr, st')
  | some _ => return (.hdrResp hdr, st')

/-- Shared clean Lean-level `accept` core parameterized by a `decKdfPlug` over `StateT σ ProbComp`. -/
@[expose] def activeAcceptCore {S : Setup} {σ : Type} (P : Primitives) (isOpk : Bool)
    (sid : SessionId S) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (decKdfPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (st : ActiveCoreState S) :
    StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) := do
  let opkIdOk := if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none
  let hdrOk := (hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
    opkIdOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) &&
    (hdr.kemCt.length == kyberCtLen)
  let usedOk :=
    if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
    else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol)
  if !(hdrOk && usedOk) then return (.noneResp, st)
  let ikAP8 := P.pow8 hdr.ikAPk
  if !activeKoskSenderOk st.principals st.advKeysP8 ikAP8 then return (.noneResp, st)
  let some (_, kEntry) := st.principals.find? fun p => p.1 == k.val | return (.noneResp, st)
  let some (_, bEntry) := st.spkBundles.find? fun p => p.1 == (k.val, j.val) | return (.noneResp, st)
  let some oEntry :=
    (if isOpk then
       match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
       | none => none
       | some (_, o) => if o.consumed then none else some o
     else some ⟨[], [], [], false⟩)
    | return (.noneResp, st)
  let replayOk := !st.seenTriples.any fun t =>
    t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2
  if !replayOk then return (.noneResp, st)
  if !P.isCanonical hdr.ekAPk then return (.noneResp, st)
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
  let z32 := List.replicate 32 (0 : UInt8)
  let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) &&
    dh4?.elim true (fun d4 => d4 != z32)
  if !dhOk then return (.noneResp, st)
  let (dk?, prfCache') ← decKdfPlug st bEntry hdr dh1 dh2 dh3 dh4?
  match dk? with
  | none => return (.noneResp, { st with prfCache := prfCache' })
  | some dk =>
      let opkP8? := if isOpk then some oEntry.opkPkP8 else none
      let pKeys : ActivePKeys :=
        { ikAP8 := ikAP8, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
          peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
      let drKeyRand ← StateT.lift (match st.sessions.find? fun s => s.pKeys == pKeys with
        | none => sampleDRKey96
        | some s => pure s.drKeyRand)
      let senderHon := (activeFindHonestPrin st.principals ikAP8).isSome
      let respEntry : ActiveRespSess S :=
        { sid, senderHon, tested := false, revealed := false, pKeys, drKeyReal := dk, drKeyRand }
      let opks' :=
        if isOpk then
          st.opkEntries.map fun (idx, o) =>
            if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o)
        else st.opkEntries
      let uOpk' := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
      let uNoOpk' := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK
      let triple' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
      let st' := { st with
        opkEntries := opks', respSessions := respEntry :: st.respSessions,
        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
        recvCnt := st.recvCnt + 1, prfCache := prfCache' }
      return (if senderHon then .acceptFreshResp else .drKeyResp dk, st')

/-- Shared clean Lean-level handler dispatching all 14 `KeyIndQuery` arms. -/
@[expose] def activeDispatch {S : Setup} {σ : Type} (P : Primitives)
    (roMode allowRevealDh : Bool)
    (genKem : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) :=
  match q with
  | .initPrin u => do
      if st.principals.any fun p => p.1 == u.val then return (.noneResp, st)
      let sk ← StateT.lift sampleBytes32
      let ik := P.x25519Base sk
      let p8 := P.pow8 ik
      let entry : ActivePrin := ⟨sk, ik, p8, false⟩
      return (.initPrinResp ik ik, { st with principals := (u.val, entry) :: st.principals })
  | .corruptIK u => do
      match st.principals.find? fun p => p.1 == u.val with
      | none => return (.noneResp, st)
      | some (_, hit) =>
          let prins' := st.principals.map fun (idx, e) =>
            if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
          return (.corrResp hit.secIKA0 hit.secIKA0, { st with principals := prins' })
  | .genSPK u j => do
      if st.spkBundles.any fun p => p.1 == (u.val, j.val) then return (.noneResp, st)
      let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val
        | return (.noneResp, st)
      let spkSk ← StateT.lift sampleBytes32
      let spkPk := P.x25519Base spkSk
      let spkP8 := P.pow8 spkPk
      let rSpk ← StateT.lift sampleRandom64
      let spkSig := P.sigSign uEntry.secIKA0 (encodeEC spkPk) rSpk
      let (pqPk, pqSk, slots) ← genKem st
      let rPq ← StateT.lift sampleRandom64
      let pqSig := P.sigSign uEntry.secIKA0 (encodeKEM pqPk) rPq
      let bEntry : ActiveSpk :=
        { bIdx := st.spkCnt, spkSk, spkPk, spkPkP8 := spkP8, pqSk, pqPk,
          revealed := false, revSlots := slots }
      let buOut : PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig,
          opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqPk, pqspkSig := pqSig }
      return (.bundleResp buOut,
        { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles, spkCnt := st.spkCnt + 1 })
  | .genOPK u j o => do
      if st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) then return (.noneResp, st)
      let sk ← StateT.lift sampleBytes32
      let pk := P.x25519Base sk
      let p8 := P.pow8 pk
      let entry : ActiveOpk := ⟨sk, pk, p8, false⟩
      return (.pkResp pk, { st with opkEntries := ((u.val, j.val, o.val), entry) :: st.opkEntries })
  | .initiateOPK u i bu => activeInitiateCore P true (.sendOPK u i) u bu initPlug st
  | .initiateNoOPK u i bu => activeInitiateCore P false (.sendNoOPK u i) u bu initPlug st
  | .acceptOPK k j o hdr => activeAcceptCore P true (.recvOPK k j o) k j o.val hdr decPlug st
  | .acceptNoOPK k j l hdr => activeAcceptCore P false (.recvNoOPK k j l) k j l.val hdr decPlug st
  | .testSession sid => do
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.fresh && !e.tested && !e.revealed then
            let init' := st.sessions.map fun s =>
              if s.sid == sid then { s with tested := true } else s
            return (.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand),
              { st with sessions := init' })
          else return (.noneResp, st)
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => return (.noneResp, st)
          | some r =>
              if r.senderHon && !r.tested && !r.revealed then
                let resp' := st.respSessions.map fun x =>
                  if x.sid == sid then { x with tested := true } else x
                return (.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand),
                  { st with respSessions := resp' })
              else return (.noneResp, st)
  | .roQuery sec =>
      if roMode then return (.drKeyResp (P.hkdfDerive96 sec), st)
      else return (.noneResp, st)
  | .revealDhSecrets =>
      if allowRevealDh then
        return (.dhSecretsResp (st.principals.map fun p => p.2.secIKA0)
          (st.spkBundles.map fun p => p.2.spkSk) (st.opkEntries.map fun p => p.2.opkSk)
          (st.sessions.map fun s => s.ekASk), st)
      else return (.noneResp, st)
  | .revealSessionKey sid => do
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.tested then return (.noneResp, st)
          let init' := st.sessions.map fun s =>
            if s.sid == sid then { s with revealed := true } else s
          return (.drKeyResp e.drKeyReal, { st with sessions := init' })
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => return (.noneResp, st)
          | some r =>
              if r.tested then return (.noneResp, st)
              let resp' := st.respSessions.map fun x =>
                if x.sid == sid then { x with revealed := true } else x
              return (.drKeyResp r.drKeyReal, { st with respSessions := resp' })
  | .registerKey sk => do
      if sk.length == 32 then
        let pk := P.x25519Base sk
        let p8 := P.pow8 pk
        return (.pkResp pk, { st with advKeysP8 := p8 :: st.advKeysP8 })
      else return (.noneResp, st)
  | .revealSpkSk u j => do
      match st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none => return (.noneResp, st)
      | some (_, hit) =>
          let spks' := st.spkBundles.map fun (idx, b) =>
            if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)
          return (.spkSkResp hit.spkSk, { st with spkBundles := spks' })

/-- Clean Lean-level `kemIndCca` challenger step for fixed `(bStar, sStar, pkStar, skStar, ctStar, ssStar)`. -/
@[expose] def activeKemChalStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (pkStar skStar ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let kCutoff := bStar * M_send + sStar + 1
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun st' => do
      if st'.spkCnt == bStar then
        let slots ← StateT.lift (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)
        return (pkStar, [], slots)
      else
        let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
        let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
        return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              let ct := slot.ct
              let ss := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx kCutoff ct with
                | none => slot.ss0
                | some hit => hit.randSs
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx kCutoff hdr.kemCt with
      | some hit =>
          return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
      | none =>
          let ss? :=
            if bEntry.bIdx == bStar then
              if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none
              else P.kemDecaps skStar hdr.kemCt
            else P.kemDecaps bEntry.pqSk hdr.kemCt
          match ss? with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
  Prod.fst <$> (activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run ()

/-- Full `unifSpec + keyIndSpec S` `QueryImpl` for `activeKemChalStep`. -/
@[expose] def activeKemChalImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (pkStar skStar ctStar ssStar : Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    ((fun q => StateT.mk fun st =>
        activeKemChalStep P M_send roMode allowRevealDh bStar sStar
          pkStar skStar ctStar ssStar q st) :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

/-- Clean Lean-level `kemIndCca` challenger run at fixed `(bStar, sStar, bBit)`. -/
@[expose] def activeKemChalRun (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    (bStar sStar : Nat) (bBit : Bool) : ProbComp Bool := do
  let (pkStar, skStar) ← sampleKemKeyGen P
  let rStar ← sampleCoins32
  match P.kemEncaps pkStar rStar with
  | none => $ᵗ Bool
  | some (ss0, ctStar) =>
      let ss1 ← sampleBytes32
      let ssStar := if bBit then ss0 else ss1
      let secb ← $ᵗ Bool
      let (b', finalSt) ←
        (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
          pkStar skStar ctStar ssStar) A.run).run (ActiveCoreState.empty S secb)
      if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-- Clean Lean-level `hkdfPrf` challenger step at fixed `(bStar, sStar, bBit, ssChal)` with
stateful challenger cache `List (HkdfPrfQuery × DRKey)`. -/
@[expose] def activePrfChalStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (bBit : Bool) (ssChal : Bytes)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    StateT (List (HkdfPrfQuery × DRKey)) ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let kStar := bStar * M_send + sStar
  let evalSlot (st' : ActiveCoreState S) (bIdx sMin : Nat) (randSs dh1 dh2 dh3 : Bytes)
      (dh4? : Option Bytes) :
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (DRKey × List ActivePrfEntry) := do
    let pairIdx := bIdx * M_send + sMin
    if pairIdx < kStar then
      match activeFindPrfCache st'.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
      | some dk => return (dk, st'.prfCache)
      | none =>
          let dk ← StateT.lift sampleDRKey96
          return (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
    else if pairIdx == kStar then
      let qPrf := dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)
      if bBit then
        return (P.hkdfDerive96 (qPrf.buildIkm ssChal), st'.prfCache)
      else
        let cache ← get
        match cache.find? fun (q', _) => q' == qPrf with
        | some (_, dk) => return (dk, st'.prfCache)
        | none =>
            let dk ← StateT.lift sampleDRKey96
            set ((qPrf, dk) :: cache)
            return (dk, st'.prfCache)
    else
      return (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st'.prfCache)
  let genKem : ActiveCoreState S →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              match activeFirstSlot bE.revSlots slot.ct with
              | none => return none
              | some slotMin =>
                  let (dk, cache') ← evalSlot st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
                  return some (slot.ct, dk, cache')
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlot bEntry.revSlots hdr.kemCt with
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
      | some slotMin =>
          let (dk, cache') ← evalSlot st' bEntry.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
          return (some dk, cache')
  activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st

/-- Full `unifSpec + keyIndSpec S` `QueryImpl` for `activePrfChalStep`. -/
@[expose] def activePrfChalImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (bBit : Bool) (ssChal : Bytes) :
    QueryImpl (unifSpec + keyIndSpec S)
      (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp) +
    ((fun q => StateT.mk fun (st, cCache) => do
        let ((resp, st'), cCache') ←
          (activePrfChalStep P M_send roMode allowRevealDh bStar sStar bBit ssChal q st).run cCache
        return (resp, (st', cCache'))) :
      QueryImpl (keyIndSpec S)
        (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp))

/-- Clean Lean-level `hkdfPrf` challenger run at fixed `(bStar, sStar, bBit)`. -/
@[expose] def activePrfChalRun (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    (bStar sStar : Nat) (bBit : Bool) : ProbComp Bool := do
  let ssChal ← sampleBytes32
  let secb ← $ᵗ Bool
  let (b', finalSt, _) ←
    (simulateQ (activePrfChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar bBit ssChal)
      A.run).run (ActiveCoreState.empty S secb, [])
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-! ## §5. DSL Adversary Wrappers, `CoreCapInv`, & Exact `evalDist` Bridge Theorems -/

/-- Direct DSL-evaluated `KemIndCcaAdv` wrapping `hndlKemCcaActiveRed`. -/
@[expose] def dslKemCcaAdv (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) : KemIndCcaAdv where
  run pk ct ss :=
    (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).eval (fun _ => A.run) (pk, ct, ss)
  q_dec := hndlKemDecQueryBudget S b
  q_prim := SignalPqxdh.primQueryBudget S b

/-- Direct DSL-evaluated `HkdfPrfAdv` wrapping `hndlHkdfPrfActiveRed`. -/
@[expose] def dslHkdfPrfAdv (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) : HkdfPrfAdv where
  run :=
    (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval (fun _ => A.run) ()
  q_prf := hndlHkdfPrfQueryBudget S b
  q_prim := SignalPqxdh.primQueryBudget S b

private structure CoreCapInv (S : Setup) (b : QueryBudget) (st : ActiveCoreState S) (onCnt : Nat) :
    Prop where
  onLe     : onCnt ≤ activeMOn S b
  prinsLe  : st.principals.length ≤ onCnt
  prinsLt  : ∀ p ∈ st.principals, p.1 < S.N_id
  prinsNd  : (st.principals.map Prod.fst).Nodup
  spksEq   : st.spkBundles.length = st.spkCnt
  spkLeOn  : st.spkCnt ≤ onCnt
  spksLt   : ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  spksNd   : (st.spkBundles.map Prod.fst).Nodup
  slotsLen : ∀ p ∈ st.spkBundles, p.2.revSlots.length ≤ activeMSend S b
  opksLe   : st.opkEntries.length ≤ onCnt
  opksLt   : ∀ p ∈ st.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  opksNd   : (st.opkEntries.map Prod.fst).Nodup
  advLe    : st.advKeysP8.length ≤ onCnt
  sendEq   : st.sessions.length = st.sendCnt
  recvEq   : st.respSessions.length = st.recvCnt
  uOpkLe   : st.usedRecvOPK.length ≤ st.recvCnt
  uNoOpkLe : st.usedRecvNoOPK.length ≤ st.recvCnt
  seenLe   : st.seenTriples.length ≤ st.recvCnt
  srLeOn   : st.sendCnt + st.recvCnt ≤ onCnt
  prfLe    : st.prfCache.length ≤ st.sendCnt + st.recvCnt
  sendLe   : st.sendCnt ≤ activeMSend S b
  recvLe   : st.recvCnt ≤ activeMRecv S b

private theorem nodup_nat_lt_bound {N : Nat} {L : List Nat} (hNd : L.Nodup)
    (hLt : ∀ x ∈ L, x < N) : L.length ≤ N := by
  have hSub : L.toFinset ⊆ Finset.range N := fun x hx =>
    Finset.mem_range.mpr (hLt x (List.mem_toFinset.mp hx))
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hSub
    _ = N := Finset.card_range N

private theorem nodup_nat_lt_of_not_mem {N : Nat} {L : List Nat} (hNd : L.Nodup)
    (hLt : ∀ x ∈ L, x < N) {x : Nat} (hx : x < N) (hNot : x ∉ L) : L.length < N := by
  have h := nodup_nat_lt_bound (L := x :: L) (List.nodup_cons.mpr ⟨hNot, hNd⟩) (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'; exact hx; exact hLt y hy')
  simp only [List.length_cons] at h; omega

private theorem nodup_nat2_lt_bound {N1 N2 : Nat} {L : List (Nat × Nat)} (hNd : L.Nodup)
    (hLt : ∀ p ∈ L, p.1 < N1 ∧ p.2 < N2) : L.length ≤ N1 * N2 := by
  have hSub : L.toFinset ⊆ Finset.range N1 ×ˢ Finset.range N2 := fun p hp => by
    have h := hLt p (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    _ ≤ (Finset.range N1 ×ˢ Finset.range N2).card := Finset.card_le_card hSub
    _ = N1 * N2 := by simp [Finset.card_product]

private theorem nodup_nat2_lt_of_not_mem {N1 N2 : Nat} {L : List (Nat × Nat)} (hNd : L.Nodup)
    (hLt : ∀ p ∈ L, p.1 < N1 ∧ p.2 < N2) {p : Nat × Nat} (hp : p.1 < N1 ∧ p.2 < N2)
    (hNot : p ∉ L) : L.length < N1 * N2 := by
  have h := nodup_nat2_lt_bound (L := p :: L) (List.nodup_cons.mpr ⟨hNot, hNd⟩) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq'; exact hp; exact hLt q hq')
  simp only [List.length_cons] at h; omega

private theorem nodup_nat3_lt_bound {N1 N2 N3 : Nat} {L : List (Nat × Nat × Nat)} (hNd : L.Nodup)
    (hLt : ∀ p ∈ L, p.1 < N1 ∧ p.2.1 < N2 ∧ p.2.2 < N3) : L.length ≤ N1 * N2 * N3 := by
  have hSub : L.toFinset ⊆ Finset.range N1 ×ˢ (Finset.range N2 ×ˢ Finset.range N3) := fun p hp => by
    have h := hLt p (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.2.1, Finset.mem_range.mpr h.2.2⟩⟩
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    _ ≤ (Finset.range N1 ×ˢ (Finset.range N2 ×ˢ Finset.range N3)).card := Finset.card_le_card hSub
    _ = N1 * N2 * N3 := by simp [Finset.card_product, Nat.mul_assoc]

private theorem nodup_nat3_lt_of_not_mem {N1 N2 N3 : Nat} {L : List (Nat × Nat × Nat)} (hNd : L.Nodup)
    (hLt : ∀ p ∈ L, p.1 < N1 ∧ p.2.1 < N2 ∧ p.2.2 < N3) {p : Nat × Nat × Nat}
    (hp : p.1 < N1 ∧ p.2.1 < N2 ∧ p.2.2 < N3) (hNot : p ∉ L) : L.length < N1 * N2 * N3 := by
  have h := nodup_nat3_lt_bound (L := p :: L) (List.nodup_cons.mpr ⟨hNot, hNd⟩) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq'; exact hp; exact hLt q hq')
  simp only [List.length_cons] at h; omega

private theorem CoreCapInv.prins_le_MId {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.principals.length ≤ activeMId S b :=
  Nat.le_min.mpr ⟨le_trans h.prinsLe h.onLe, by
    simpa using nodup_nat_lt_bound h.prinsNd (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact h.prinsLt p hp)⟩

private theorem CoreCapInv.spks_le_MSpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.spkBundles.length ≤ activeMSpk S b :=
  Nat.le_min.mpr ⟨by have := h.spksEq; have := h.spkLeOn; have := h.onLe; omega, by
    simpa [Setup.N_spk_tot] using nodup_nat2_lt_bound h.spksNd (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact h.spksLt p hp)⟩

private theorem CoreCapInv.opks_le_MOpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.opkEntries.length ≤ activeMOpk S b :=
  Nat.le_min.mpr ⟨le_trans h.opksLe h.onLe, by
    simpa [Setup.N_opk_tot, Setup.N_spk_tot] using nodup_nat3_lt_bound h.opksNd (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact h.opksLt p hp)⟩

private theorem CoreCapInv.prf_le_MSess {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.prfCache.length ≤ activeMSess S b := by
  refine Nat.le_min.mpr ⟨le_trans h.prfLe (le_trans h.srLeOn h.onLe), ?_⟩
  have hS : st.sendCnt ≤ S.N_send_tot := le_trans h.sendLe (Nat.min_le_right _ _)
  have hR : st.recvCnt ≤ S.N_recv_tot := le_trans h.recvLe (Nat.min_le_right _ _)
  have := h.prfLe; unfold Setup.N_sess_tot; omega

private theorem CoreCapInv.empty (S : Setup) (b : QueryBudget) (secb : Bool) :
    CoreCapInv S b (ActiveCoreState.empty S secb) 0 where
  onLe := Nat.zero_le _
  prinsLe := le_rfl; prinsLt _ h := nomatch h; prinsNd := List.nodup_nil
  spksEq := rfl; spkLeOn := le_rfl; spksLt _ h := nomatch h; spksNd := List.nodup_nil
  slotsLen _ h := nomatch h
  opksLe := le_rfl; opksLt _ h := nomatch h; opksNd := List.nodup_nil
  advLe := le_rfl; sendEq := rfl; recvEq := rfl; uOpkLe := le_rfl; uNoOpkLe := le_rfl
  seenLe := le_rfl; srLeOn := le_rfl; prfLe := le_rfl
  sendLe := Nat.zero_le _; recvLe := Nat.zero_le _

private theorem CoreCapInv.incOn {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b) :
    CoreCapInv S b st (onCnt + 1) :=
  { h with onLe := hOn, prinsLe := by have := h.prinsLe; omega,
           spkLeOn := by have := h.spkLeOn; omega, opksLe := by have := h.opksLe; omega,
           advLe := by have := h.advLe; omega, srLeOn := by have := h.srLeOn; omega }

private theorem dispatchKeyIndQ_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {σT R : Ty pqAtomicSig}
    (a1 : Comp pqAtomicOps I [.base (.fin S.N_id), σT, keyIndQT S] R)
    (a2 : Comp pqAtomicOps I [.base (.fin S.N_id), σT, keyIndQT S] R)
    (a3 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), σT, keyIndQT S] R)
    (a4 : Comp pqAtomicOps I
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
       σT, keyIndQT S] R)
    (a5 : Comp pqAtomicOps I
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) bundleT), σT, keyIndQT S] R)
    (a6 : Comp pqAtomicOps I
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) bundleT), σT, keyIndQT S] R)
    (a7 : Comp pqAtomicOps I
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) hdrT)),
       σT, keyIndQT S] R)
    (a8 : Comp pqAtomicOps I
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) hdrT)),
       σT, keyIndQT S] R)
    (a9 : Comp pqAtomicOps I [sidT S, σT, keyIndQT S] R)
    (a10 : Comp pqAtomicOps I [PB 192, σT, keyIndQT S] R)
    (a11 : Comp pqAtomicOps I [.unit, σT, keyIndQT S] R)
    (a12 : Comp pqAtomicOps I [sidT S, σT, keyIndQT S] R)
    (a13 : Comp pqAtomicOps I [PB 32, σT, keyIndQT S] R)
    (a14 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), σT, keyIndQT S] R)
    (s : σT.denote) (q : KeyIndQuery S) :
    let ρ : Env [σT, keyIndQT S] := .cons s (.cons (keyIndQenc q) .nil)
    (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval ρ =
      match q with
      | .initPrin u => a1.eval (.cons u ρ)
      | .corruptIK u => a2.eval (.cons u ρ)
      | .genSPK u j => a3.eval (.cons (u, j) ρ)
      | .genOPK u j o => a4.eval (.cons (u, (j, o)) ρ)
      | .initiateOPK u i bu => a5.eval (.cons (u, (i, bundleV bu)) ρ)
      | .initiateNoOPK u i bu => a6.eval (.cons (u, (i, bundleV bu)) ρ)
      | .acceptOPK k j o hdr => a7.eval (.cons (k, (j, (o, hdrV hdr))) ρ)
      | .acceptNoOPK k j l hdr => a8.eval (.cons (k, (j, (l, hdrV hdr))) ρ)
      | .testSession sid => a9.eval (.cons (sidV sid) ρ)
      | .roQuery sec => a10.eval (.cons sec ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ)
      | .revealSessionKey sid => a12.eval (.cons (sidV sid) ρ)
      | .registerKey sk => a13.eval (.cons sk ρ)
      | .revealSpkSk u j => a14.eval (.cons (u, j) ρ) := by
  have hWk : ∀ {Γ' : List (Ty pqAtomicSig)} {A B R' : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I (A :: Γ') R') (x : A.denote) (y : B.denote) (ρ' : Env Γ'),
      (compRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 c).eval
        (.cons x (.cons y ρ')) = c.eval (.cons x ρ') := fun c x y ρ' =>
    compRename_eval c _ (.cons x ρ') (.cons x (.cons y ρ')) fun v => by cases v <;> rfl
  cases q <;>
    simp only [dispatchKeyIndQ, keyIndQenc, Comp.eval, Expr.eval, Env.get, Expr.v0, hWk]

private theorem expr_eval_and {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (Expr.and a b).eval ρ = (a.eval ρ && b.eval ρ) := rfl

private theorem eval_caseOpt_isSome {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt t)) (ρ : Env Γ) :
    (Expr.caseOpt e (.bool false) (.bool true)).eval ρ = (e.eval ρ).isSome := by
  simp only [Expr.eval]; cases e.eval ρ <;> rfl

private theorem eval_caseOpt_isNone {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt t)) (ρ : Env Γ) :
    (Expr.caseOpt e (.bool true) (.bool false)).eval ρ = (e.eval ρ).isNone := by
  simp only [Expr.eval]; cases e.eval ρ <;> rfl

private theorem eval_caseOpt_opkLen {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (.prod PU32 (PB 32)))) (ρ : Env Γ) :
    (Expr.caseOpt e (.bool true) (.eqN (ePbLen 32 (.snd (.var .zero))) (.nat 32))).eval ρ =
      ((e.eval ρ).map fun p => p.2.length == 32).getD true := by
  simp only [Expr.eval, Env.get, ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval]
  cases e.eval ρ with
  | none => rfl
  | some p => by_cases h : p.2.length = 32 <;> simp [h]

private theorem eval_caseOpt_opkLookup {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))) (ρ : Env Γ) :
    (Expr.caseOpt e .none (.ite (oeCons (.snd (.var .zero))) .none (.some (.snd (.var .zero))))).eval ρ =
      (e.eval ρ).bind (fun p => if p.2.2.2.2 then none else some p.2) := by
  simp only [Expr.eval, Env.get, oeCons]
  cases e.eval ρ with
  | none => rfl
  | some p => rfl

private theorem eval_caseOpt_dh4Zero {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ) :
    (Expr.caseOpt e (.bool true) (.not (ePbEq 32 32 (.var .zero) eZero32))).eval ρ =
      ((e.eval ρ).map fun d4 => d4 != List.replicate 32 0).getD true := by
  simp only [Expr.eval, Env.get, ePbEq, eZero32, pqOp, pqAtomicOps, AtomicPureOp.eval]
  cases e.eval ρ with
  | none => rfl
  | some d4 => simp [bne]

private theorem eval_caseOpt_mapFst {Γ : List (Ty pqAtomicSig)} {t1 t2 : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt (.prod t1 t2))) (ρ : Env Γ) :
    (Expr.caseOpt e .none (.some (.fst (.var .zero)))).eval ρ = (e.eval ρ).map Prod.fst := by
  simp only [Expr.eval, Env.get]; cases e.eval ρ <;> rfl

set_option maxHeartbeats 800000 in
/-- Continuation-passing step congruence for `initiateCoreC` vs `activeInitiateCore`. -/
private theorem sim_initiateCoreC {C : ChallengerOracle} {σ α : Type}
    (S : Setup) (P : Primitives) (b : QueryBudget) (isOpk : Bool)
    (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    {qT : Ty pqAtomicSig} (q : KeyIndQuery S) (qVal : qT.denote)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT)
    (hSidE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (mkSid e).eval ρ = sidV sid)
    (hUE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getU e).eval ρ = u)
    (hBuE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getBu e).eval ρ = bundleV bu)
    (initPlugDSL : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (initPlugLean : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (hSend : st.sendCnt < activeMSend S b)
    (contDSL : KeyIndResponse → (hndlStateT S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState S → σ → ProbComp α)
    (hCont : ∀ resp st' rem' s₁, CoreCapInv S b st' (onCnt + 1) →
      st'.sendCnt ≤ st.sendCnt + 1 → st'.recvCnt ≤ st.recvCnt → remChal - decAmt ≤ rem' →
      contDSL resp (st'.toV bStar sStar chalIn (onCnt + 1) rem') s₁ = contLean resp st' s₁)
    (hPlug : ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
      (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
      (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
      (d1 d2 d3 : Bytes) (d4? : Option Bytes)
      (kD : Option (Bytes × drKeyT.denote × Nat × List prfCacheEntryT.denote) → σ → ProbComp α)
      (kL : Option (Bytes × DRKey × List ActivePrfEntry) → σ → ProbComp α),
      ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
      ρ.get buv = bundleV bu →
      ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
      (∀ res rem' s₁, remChal - decAmt ≤ rem' →
        (∀ ct dk c', res = some (ct, dk, c') → c'.length ≤ st.prfCache.length + 1) →
        kD (res.map fun (ct, dk, c') => (ct, (drKeyV dk, (rem', c'.map activePrfEntryToV)))) s₁ =
          kL res s₁) →
      ((simulateQ (chalFullImpl P cImpl) ((initPlugDSL stv buv d1v d2v d3v d4v).eval ρ)).run s₀ >>=
        fun p => kD p.1 p.2) =
      ((initPlugLean st bu d1 d2 d3 d4?).run s₀ >>= fun p => kL p.1 p.2)) :
    ((simulateQ (chalFullImpl P cImpl)
        ((initiateCoreC (C := C) S b isOpk mkSid getU getBu initPlugDSL).eval
          (.cons qVal (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((activeInitiateCore P isOpk sid u bu initPlugLean st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId
  have hLenS := hInv.spks_le_MSpk
  have hLenO := hInv.opks_le_MOpk
  have hLenA : st.advKeysP8.length ≤ activeMOn S b := le_trans hInv.advLe hInv.onLe
  have hLenI : st.sessions.length ≤ activeMSend S b := hInv.sendEq ▸ hInv.sendLe
  have hLenR : st.respSessions.length ≤ activeMRecv S b := hInv.recvEq ▸ hInv.recvLe
  have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
  have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  have hExprIte : ∀ {Δ} {t : Ty pqAtomicSig} (c : Bool) (e1 e2 : Expr pqAtomicOps Δ t) (ρ : Env Δ),
      (if c then e1 else e2).eval ρ = if c then e1.eval ρ else e2.eval ρ := fun c _ _ _ => by
    cases c <;> rfl
  -- Begin evaluation
  have hGuard :
      (Expr.lt (stOnCnt (hv (Var.zero.succ : Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S))))
        (.nat (activeMOn S b))).eval
        (.cons qVal (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))) = true := by
    simp [hv, HExt.wk, Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV, hOn]
  simp only [initiateCoreC, activeInitiateCore, guardOnline, letV, Comp.eval, hGuard, ↓reduceIte,
    expr_eval_and, hExprIte, eval_caseOpt_isSome, eval_caseOpt_isNone, eval_caseOpt_opkLen]
  simp only [hv, HExt.wk, Expr.eval, Env.get, stSendCnt, stCtrs, stCtrl, stInitSess, stSess,
    ActiveCoreState.toV, hSend, decide_true, hSidE, hBuE,
    buOpkB?, buIkB, buSpkB, buPqspkB, ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval,
    bundleV, Bool.true_and, pure_bind]
  rw [List.take_of_length_le (by simpa using hLenI :
    (st.sessions.map ActiveInitSess.toV).length ≤ activeMSend S b), list_any_map]
  have hSidEq : ∀ (bV : bundleT.denote) (stV : (hndlStateT S).denote),
      (fun s : ActiveInitSess S =>
        (eSidEq S (isSid (.var .zero)) (wkE (.var (.succ .zero)))).eval
          (.cons s.toV (.cons bV (.cons (sidV sid) (.cons qVal
            (.cons stV (.cons (keyIndQenc q) .nil))))))) =
      (fun s => s.sid == sid) := by
    intro bV stV; funext s
    rw [eSidEq_eval, wkE_eval]
    simp [isSid, Expr.eval, Env.get, ActiveInitSess.toV, sidOfV_sidV]
  simp only [hSidEq]
  have hD : ∀ (a b : Nat), decide (a = b) = (a == b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  have hLenOpt :
      (match bu.opkB? with | none => true | some (_, opk) => opk.length == 32) =
      (bu.opkB?.map fun p => p.2.length == 32).getD true := by
    cases bu.opkB? <;> rfl
  simp only [hLenOpt, hD, Bool.and_assoc]
  cases hPre : ((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
      ((bu.ikB.length == 32) && ((bu.spkB.length == 32) && ((bu.pqspkB.length == kyberPkLen) &&
        (((bu.opkB?.map fun p => p.2.length == 32).getD true) &&
        !st.sessions.any fun s => s.sid == sid))))) with
  | false =>
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Expr.eval, Env.get,
        rNone, incOnState, incOnCtrl, stReplay, stCtrl, keyIndRdec,
        simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp st remChal s₀ hInc (Nat.le_succ _) le_rfl hRemLe
  | true =>
      simp only [↓reduceIte, Bool.not_true, caseOptV, Comp.eval, Expr.eval, Env.get,
        stPrins, stKeys,
        List.take_of_length_le (by simpa using hLenP :
          (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
        list_find?_map, wkE_eval, eFinVal, pqOp, hUE, pqAtomicOps, AtomicPureOp.eval]
      have hFU : (st.principals.find? fun x => decide (x.1 = u.val)) =
          st.principals.find? fun p => p.1 == u.val := rfl
      rw [hFU]
      cases hFindU : st.principals.find? fun p => p.1 == u.val with
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState, incOnCtrl,
            stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc (Nat.le_succ _) le_rfl hRemLe
      | some uPair =>
          rcases uPair with ⟨uIdx, uEntry⟩
          simp only [Option.map_some, bindV, Comp.eval, simulateQ_bind, StateT.run_bind]
          rw [sim_qPrim P cImpl]
          simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          rw [sim_qPrim P cImpl]
          simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _) (a₂ := pure (bu.opkB?.map (fun (_, opk) => P.pow8 opk), s₀)) (by
            cases hO : bu.opkB? with
            | none => simp [simulateQ_pure, StateT.run_pure]
            | some p =>
                simp only [simulateQ_bind, StateT.run_bind]
                rw [sim_qPrim P cImpl]
                simp [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, simulateQ_pure, StateT.run_pure]))) ?_
          rw [pure_bind]
          rw [eKoskBundleOk_eval (activeMId S b) (activeMSpk S b) (activeMOpk S b) (activeMOn S b)
            _ _ _ _ _ _ _ _ st.principals st.spkBundles st.opkEntries
            rfl rfl rfl hLenP hLenS hLenO
            (by exact hLenA)]
          simp only [stAdv, stKeys, Expr.eval, Env.get]
          cases hKosk : activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
              (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) with
          | false =>
              simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Expr.eval,
                rNone, incOnState, incOnCtrl, stReplay, stCtrl,
                keyIndRdec, simulateQ_pure]
              exact hCont .noneResp st remChal s₀ hInc (Nat.le_succ _) le_rfl hRemLe
          | true =>
              simp only [↓reduceIte, Bool.not_true, simulateQ_bind,
                StateT.run_bind]
              rw [eResolveSigPk_eval (activeMId S b) _ _ _ _ st.principals rfl hLenP]
              simp only [Expr.eval, Env.get]
              rw [sim_qPrim P cImpl]
              simp only [primImpl, PTag.enc, PTag.dec, eEncodeEC1569_eval, buSpkSig,
                Expr.eval, Env.get, pure_bind]
              rw [sim_qPrim P cImpl]
              simp only [primImpl, PTag.enc, PTag.dec, eEncodeKEM1569_eval, buPqspkSig,
                Expr.eval, Env.get, pure_bind]
              cases hSig : (P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                  (encodeEC bu.spkB) bu.spkSig &&
                P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                  (encodeKEM bu.pqspkB) bu.pqspkSig) with
              | false =>
                  simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Expr.eval,
                    rNone, incOnState, incOnCtrl, stReplay, stCtrl,
                    keyIndRdec, simulateQ_pure]
                  exact hCont .noneResp st remChal s₀ hInc (Nat.le_succ _) le_rfl hRemLe
              | true =>
                  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, simulateQ_bind,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                  rw [sim_sampBytes32 P cImpl]
                  simp only [bind_assoc, pure_bind]
                  refine congrArg (sampleBytes32 >>= ·) (funext fun ekASk => ?_)
                  rw [sim_qPrim P cImpl]
                  simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                  rw [sim_qPrim P cImpl]
                  simp only [primImpl, PTag.enc, PTag.dec, peSec, Expr.eval, Env.get,
                    ActivePrin.toV, pure_bind]
                  rw [sim_qPrim P cImpl]
                  simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                  rw [sim_qPrim P cImpl]
                  simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                  refine Eq.trans (congrArg (· >>= _) (a₂ := pure (bu.opkB?.map (fun (_, opk) => P.x25519 ekASk opk), s₀)) (by
                    cases hO : bu.opkB? with
                    | none => simp [simulateQ_pure, StateT.run_pure]
                    | some p =>
                        simp only [simulateQ_bind, StateT.run_bind]
                        rw [sim_qPrim P cImpl]
                        simp [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, simulateQ_pure, StateT.run_pure])) ?_
                  rw [pure_bind]
                  dsimp only
                  have hPlugU : ∀ {Δ} (ρ : Env Δ) stv buv d1v d2v d3v d4v d1 d2 d3 d4?
                      (fD : Option (Bytes × drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
                      (fL : Option (Bytes × DRKey × List ActivePrfEntry) × σ → ProbComp α),
                      ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
                      ρ.get buv = bundleV bu →
                      ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
                      (∀ res rem' s₁, remChal - decAmt ≤ rem' →
                        (∀ ct dk c', res = some (ct, dk, c') → c'.length ≤ st.prfCache.length + 1) →
                        fD (res.map fun (ct, dk, c') => (ct, (drKeyV dk, (rem', c'.map activePrfEntryToV))), s₁) =
                          fL (res, s₁)) →
                      ((simulateQ (chalFullImpl P cImpl) ((initPlugDSL stv buv d1v d2v d3v d4v).eval ρ)).run s₀ >>= fD) =
                      ((initPlugLean st bu d1 d2 d3 d4?).run s₀ >>= fL) :=
                    fun ρ stv buv d1v d2v d3v d4v d1 d2 d3 d4? fD fL h1 h2 h3 h4 h5 h6 hk =>
                      hPlug ρ stv buv d1v d2v d3v d4v d1 d2 d3 d4?
                        (fun a b => fD (a, b)) (fun a b => fL (a, b)) h1 h2 h3 h4 h5 h6 hk
                  apply hPlugU
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  intro res rem' s₁ hRem' hPrfLen
                  cases res with
                  | none =>
                      simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                        incOnCtrl, stReplay, stCtrl, keyIndRdec,
                        simulateQ_pure, StateT.run_pure, pure_bind]
                      exact hCont .noneResp st remChal s₁ hInc (Nat.le_succ _) le_rfl hRemLe
                  | some triple =>
                      rcases triple with ⟨kemCt, drKeyReal, prfCache'⟩
                      simp only [Option.map_some, Expr.eval, Env.get, simulateQ_bind,
                        StateT.run_bind, StateT.run_lift, simulateQ_pure, StateT.run_pure, peIkP8]
                      let pKeys : ActivePKeys :=
                        { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                          peerSpkP8 := P.pow8 bu.spkB,
                          peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                          ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                      simp only [stRespSess, stSess, Expr.eval, Env.get]
                      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
                        (a₂ := (match st.respSessions.find? fun r => pKeys == r.pKeys with
                          | none => sampleDRKey96
                          | some r => pure r.drKeyRand) >>= fun dk => pure (drKeyV dk, s₁)) (by
                        have hFindR : ∀ {Γ} (env : Env Γ) (pkV : partnerKeysT.denote), pkV = pKeys.toV →
                            (((st.respSessions.map ActiveRespSess.toV).take (activeMRecv S b)).find? fun rV =>
                              (ePartnerKeysEq (wkE (.var .zero)) (rsPKeys (.var .zero))).eval
                                (.cons (t := respSessT S) rV (.cons (t := partnerKeysT) pkV env))) =
                            (st.respSessions.find? fun r => pKeys == r.pKeys).map ActiveRespSess.toV := by
                          intro Γ env pkV hPK
                          rw [List.take_of_length_le (by simpa using hLenR), list_find?_map]
                          congr 1; congr 1; funext r
                          exact ePartnerKeysEq_eval _ _ _ pKeys r.pKeys
                            (by rw [wkE_eval]; exact hPK) (by simp [rsPKeys, Expr.eval, Env.get, ActiveRespSess.toV])
                        rw [hFindR]
                        · cases st.respSessions.find? fun r => pKeys == r.pKeys with
                          | none => exact sim_sampDRKey96 P cImpl _ s₁
                          | some r => simp [rsDkRand, Expr.eval, Env.get, ActiveRespSess.toV,
                              simulateQ_pure, StateT.run_pure]
                        · rfl))) ?_
                      simp only [bind_assoc, pure_bind]
                      congr 1; funext drKeyRand
                      rw [eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals rfl hLenP,
                        eCheckBundleProv_eval (activeMId S b) (activeMSpk S b) (activeMOpk S b)
                          _ _ _ _ _ _ _ _ st.principals st.spkBundles st.opkEntries rfl rfl rfl
                          hLenP hLenS hLenO,
                        eFindHonestPrin_eval (activeMId S b) _ _ _ st.principals rfl hLenP]
                      have hInvRand : CoreCapInv S b
                          { st with
                            sessions :=
                              { sid, fresh := activeIsHonestUncorrupted st.principals (P.pow8 bu.ikB),
                                spkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                                  (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                  (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                                opkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                                  (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                  (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                                pqspkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                                  (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                  (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                                tested := false, revealed := false, pKeys, ekASk, drKeyReal,
                                drKeyRand } :: st.sessions,
                            sendCnt := st.sendCnt + 1, prfCache := prfCache' } (onCnt + 1) := by
                        have hPL := hPrfLen kemCt drKeyReal prfCache' rfl
                        exact {
                          hInc with
                          sendEq := by simp [hInv.sendEq],
                          srLeOn := by dsimp only; have := hInv.srLeOn; omega,
                          prfLe := by dsimp only; have := hInv.prfLe; omega,
                          sendLe := hSend }
                      have hDkOf : @drKeyOfV 0 Empty (@drKeyV 0 Empty drKeyReal) = drKeyReal := by cases drKeyReal; rfl
                      cases hFH : activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                      | none =>
                          simp only [rInitUnfresh, mkState]
                          simp only [Expr.eval, Env.get, hFH, Option.map_none, keyIndRdec,
                            peIk, buSpkId, buPqspkId, stKeys, stReplay, stCtrl, stSpks, stOpks,
                            stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar,
                            stChalIn, stCtrs, stOnCnt, stSpkCnt, stRecvCnt]
                          have hC := hCont
                            (.initUnfreshResp drKeyReal ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId,
                              bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩)
                            _ rem' s₁ hInvRand le_rfl le_rfl hRem'
                          cases hO : bu.opkB? <;>
                            simpa [hO, hFH, hDkOf, hdrOfV, ActiveCoreState.toV, ActiveInitSess.toV,
                              ActivePKeys.toV, ActivePrin.toV, pKeys] using hC
                      | some _ =>
                          simp only [rHdr, mkState]
                          simp only [Expr.eval, Env.get, hFH, Option.map_some, keyIndRdec, wkE_eval,
                            peIk, buSpkId, buPqspkId, stKeys, stReplay, stCtrl, stSpks, stOpks,
                            stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar,
                            stChalIn, stCtrs, stOnCnt, stSpkCnt, stRecvCnt]
                          have hC := hCont
                            (.hdrResp ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId,
                              bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩)
                            _ rem' s₁ hInvRand le_rfl le_rfl hRem'
                          cases hO : bu.opkB? <;>
                            simpa [hO, hFH, hdrOfV, ActiveCoreState.toV, ActiveInitSess.toV,
                              ActivePKeys.toV, ActivePrin.toV, pKeys] using hC

set_option maxHeartbeats 800000 in
private theorem eval_caseOpt_dh4 {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ) :
    (Expr.caseOpt e (.bool true) (.not (ePbEq 32 32 (.var .zero) eZero32))).eval ρ =
      (e.eval ρ).elim true (fun d => d != List.replicate 32 0) := by
  simp only [Expr.eval, ePbEq, eZero32, pqOp, pqAtomicOps, AtomicPureOp.eval, Env.get]
  cases e.eval ρ <;> rfl

set_option maxHeartbeats 800000 in
/-- Continuation-passing step congruence for `acceptCoreC` vs `activeAcceptCore`. -/
private theorem sim_acceptCoreC {C : ChallengerOracle} {σ α : Type}
    (S : Setup) (P : Primitives) (b : QueryBudget) (isOpk : Bool)
    (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    {qT : Ty pqAtomicSig} (q : KeyIndQuery S) (qVal : qT.denote)
    (sid : SessionId S) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
    (getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT)
    (hSidE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (mkSid e).eval ρ = sidV sid)
    (hKE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getK e).eval ρ = k)
    (hJE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getJ e).eval ρ = j)
    (hOLE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getOL e).eval ρ = ol)
    (hHdrE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ qT), e.eval ρ = qVal → (getHdr e).eval ρ = hdrV hdr)
    (decPlugDSL : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))))
    (decPlugLean : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (hRecv : st.recvCnt < activeMRecv S b)
    (contDSL : KeyIndResponse → (hndlStateT S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState S → σ → ProbComp α)
    (hCont : ∀ resp st' rem' s₁, CoreCapInv S b st' (onCnt + 1) →
      st'.sendCnt ≤ st.sendCnt → st'.recvCnt ≤ st.recvCnt + 1 → remChal - decAmt ≤ rem' →
      contDSL resp (st'.toV bStar sStar chalIn (onCnt + 1) rem') s₁ = contLean resp st' s₁)
    (hPlug : ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
      (stv : Var Δ (hndlStateT S)) (bEv : Var Δ spkEntryT) (hv_ : Var Δ hdrT)
      (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
      (bE : ActiveSpk) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
      (kD : (Option drKeyT.denote × Nat × List prfCacheEntryT.denote) → σ → ProbComp α)
      (kL : (Option DRKey × List ActivePrfEntry) → σ → ProbComp α),
      ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
      ρ.get bEv = bE.toV →
      ρ.get hv_ = hdrV hdr →
      ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
      bE.revSlots.length ≤ activeMSend S b →
      (∀ res rem' s₁, remChal - decAmt ≤ rem' →
        (res.1 = none → res.2.length ≤ st.prfCache.length) →
        (∀ dk, res.1 = some dk → res.2.length ≤ st.prfCache.length + 1) →
        kD (res.1.map drKeyV, (rem', res.2.map activePrfEntryToV)) s₁ = kL res s₁) →
      ((simulateQ (chalFullImpl P cImpl) ((decPlugDSL stv bEv hv_ d1v d2v d3v d4v).eval ρ)).run s₀ >>=
        fun p => kD p.1 p.2) =
      ((decPlugLean st bE hdr d1 d2 d3 d4?).run s₀ >>= fun p => kL p.1 p.2)) :
    ((simulateQ (chalFullImpl P cImpl)
        ((acceptCoreC (C := C) S b isOpk mkSid getK getJ getOL getHdr decPlugDSL).eval
          (.cons qVal (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((activeAcceptCore P isOpk sid k j ol hdr decPlugLean st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId
  have hLenS := hInv.spks_le_MSpk
  have hLenO := hInv.opks_le_MOpk
  have hLenA : st.advKeysP8.length ≤ activeMOn S b := le_trans hInv.advLe hInv.onLe
  have hLenI : st.sessions.length ≤ activeMSend S b := hInv.sendEq ▸ hInv.sendLe
  have hLenUO : st.usedRecvOPK.length ≤ activeMRecv S b := le_trans hInv.uOpkLe hInv.recvLe
  have hLenUN : st.usedRecvNoOPK.length ≤ activeMRecv S b := le_trans hInv.uNoOpkLe hInv.recvLe
  have hLenSeen : st.seenTriples.length ≤ activeMRecv S b := le_trans hInv.seenLe hInv.recvLe
  have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
  have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  have hExprIte : ∀ {Δ} {t : Ty pqAtomicSig} (c : Bool) (e1 e2 : Expr pqAtomicOps Δ t) (ρ : Env Δ),
      (if c then e1 else e2).eval ρ = if c then e1.eval ρ else e2.eval ρ := fun c _ _ _ => by
    cases c <;> rfl
  have hUsedEq :
      (if isOpk = true then
         !((st.usedRecvOPK.take (activeMRecv S b)).any fun t => t == (k.val, j.val, ol))
       else
         !((st.usedRecvNoOPK.take (activeMRecv S b)).any fun t => t == (k.val, j.val, ol))) =
      (if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
       else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol)) := by
    rw [List.take_of_length_le hLenUO, List.take_of_length_le hLenUN]
  have hPreEq :
      (((hdr.spkId == UInt32.ofNat j.val) &&
        ((hdr.pqspkId == UInt32.ofNat j.val) &&
          ((if isOpk = true then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
            (decide (hdr.ikAPk.length = 32) &&
              (decide (hdr.ekAPk.length = 32) && (decide (hdr.kemCt.length = kyberCtLen) && true)))))) &&
        (if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
         else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol))) =
      (((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
        (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
        (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == kyberCtLen)) &&
       (if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
        else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol))) := by
    cases isOpk <;> simp [Bool.and_assoc]
  simp only [acceptCoreC, activeAcceptCore, guardOnline, letV, hv, HExt.wk, Comp.eval, Expr.eval,
    Env.get, hExprIte, eNat3Eq_eval, wkE_eval, stOnCnt, stCtrs, stCtrl, stRecvCnt, stUsedOpk,
    stUsedNoOpk, stReplay, ActiveCoreState.toV, hOn, hRecv, decide_true, ↓reduceIte, hSidE, hKE,
    hJE, hOLE, hHdrE, eFinVal, eU32Eq, eU32OfNat, ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval,
    hdSpkId, hdPqspkId, hdOpkId?, hdIkAPk, hdEkAPk, hdKemCt, hdrV, eOptU32Eq_eval, hUsedEq, hPreEq,
    pure_bind]
  cases hHdrPre : (((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == kyberCtLen)) &&
     (if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
      else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol))) with
  | false =>
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Expr.eval, Env.get,
        rNone, incOnState, incOnCtrl, stReplay, stCtrl, keyIndRdec,
        simulateQ_pure, StateT.run_pure, pure_bind]
      exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
  | true =>
      simp only [↓reduceIte, Bool.not_true, bindV, Comp.eval, simulateQ_bind, StateT.run_bind]
      rw [sim_qPrim P cImpl]
      simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
      rw [eKoskSenderOk_eval (activeMId S b) (activeMOn S b) _ _ _ _ st.principals
        (by simp [stPrins, stKeys, Expr.eval, Env.get])
        hLenP
        (by simp [stAdv, stKeys, Expr.eval, Env.get]; exact hLenA)]
      simp only [Expr.eval, Env.get, stAdv, stKeys]
      cases hKosk : activeKoskSenderOk st.principals st.advKeysP8 (P.pow8 hdr.ikAPk) with
      | false =>
          simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Expr.eval, Env.get,
            rNone, incOnState, incOnCtrl, stReplay, stCtrl, keyIndRdec,
            simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
      | true =>
          simp only [↓reduceIte, Bool.not_true, caseOptV, Comp.eval, expr_eval_and, eval_caseOpt_dh4,
            eval_caseOpt_isSome]
          simp only [Expr.eval, Env.get, stPrins, stKeys,
            List.take_of_length_le (by simpa using hLenP :
              (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
            list_find?_map, wkE_eval]
          cases hFindK : st.principals.find? fun p => p.1 == k.val with
          | none =>
              simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                incOnCtrl, stReplay, stCtrl, keyIndRdec,
                simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
          | some kPair =>
              rcases kPair with ⟨kIdx, kEntry⟩
              simp only [Option.map_some, Expr.eval, Env.get,
                stSpks, stKeys,
                List.take_of_length_le (by simpa using hLenS :
                  (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
                list_find?_map, eNat2Eq_eval, wkE_eval]
              cases hFindB : st.spkBundles.find? fun p => p.1 == (k.val, j.val) with
              | none =>
                  simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                    incOnCtrl, stReplay, stCtrl, keyIndRdec,
                    simulateQ_pure, StateT.run_pure, pure_bind]
                  exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
              | some bPair =>
                  rcases bPair with ⟨bKey, bEntry⟩
                  have hbSlots : bEntry.revSlots.length ≤ activeMSend S b :=
                    hInv.slotsLen (bKey, bEntry) (List.mem_of_find?_eq_some hFindB)
                  simp only [Option.map_some, hExprIte, eval_caseOpt_opkLookup]
                  simp only [Expr.eval, Env.get, stOpks, stKeys,
                    List.take_of_length_le (by simpa using hLenO :
                      (st.opkEntries.map fun p => (p.1, p.2.toV)).length ≤ activeMOpk S b),
                    list_find?_map, eNat3Eq_eval, wkE_eval, eEmptyPb, pqOp, pqAtomicOps,
                    AtomicPureOp.eval, pure_bind]
                  have hOpkLookup :
                      (if isOpk = true then
                        Option.bind (Option.map (fun p : (Nat × Nat × Nat) × ActiveOpk => (p.1, p.2.toV))
                            (st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol)))
                          (fun p => if p.2.2.2.2 = true then none else some p.2)
                       else some ([], [], [], false)) =
                      (if isOpk then
                         match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
                         | none => none
                         | some (_, o) => if o.consumed then none else some o
                       else some ⟨[], [], [], false⟩).map ActiveOpk.toV := by
                    cases isOpk with
                    | false => rfl
                    | true =>
                        simp only [↓reduceIte]
                        cases st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
                        | none => rfl
                        | some oPair =>
                            rcases oPair with ⟨_, ⟨sk, pk, p8, cons⟩⟩
                            cases cons <;> simp [Option.map_some, ActiveOpk.toV]
                  rw [hOpkLookup]
                  cases hOEnt : (if isOpk then
                      match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
                      | none => none
                      | some (_, o) => if o.consumed then none else some o
                    else some ⟨[], [], [], false⟩) with
                  | none =>
                      simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                        incOnCtrl, stReplay, stCtrl, keyIndRdec,
                        simulateQ_pure, StateT.run_pure, pure_bind]
                      exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
                  | some oEntry =>
                      simp only [Option.map_some, Expr.eval, Env.get, stSeenTriples,
                        stReplay, List.take_of_length_le hLenSeen, wkE_eval, ePbEq, pqOp, pqAtomicOps,
                        AtomicPureOp.eval]
                      have hRepPred :
                          (fun x : Nat × UInt32 × UInt32 × Bytes =>
                            decide (x.1 = k.val) &&
                              ((x.2.1 == hdr.pqspkId) &&
                                ((x.2.2.1 == hdr.spkId) && (hdr.ekAPk == x.2.2.2)))) =
                          (fun t : Nat × UInt32 × UInt32 × Bytes =>
                            t.1 == k.val && t.2.1 == hdr.pqspkId &&
                              t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
                        funext t; simp [Bool.and_assoc]
                      rw [hRepPred]
                      cases hRep : !st.seenTriples.any fun t =>
                          t.1 == k.val && t.2.1 == hdr.pqspkId &&
                            t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2 with
                      | false =>
                          simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte,
                            Expr.eval, Env.get, rNone, incOnState, incOnCtrl, stReplay, stCtrl,
                            keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
                          exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
                      | true =>
                          simp only [↓reduceIte, Bool.not_true, simulateQ_bind, StateT.run_bind]
                          rw [sim_qPrim P cImpl]
                          simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                          cases hCan : P.isCanonical hdr.ekAPk with
                          | false =>
                              simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte,
                                Expr.eval, Env.get, rNone, incOnState, incOnCtrl, stReplay, stCtrl,
                                keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
                              exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
                          | true =>
                              simp only [↓reduceIte, Bool.not_true, simulateQ_bind, StateT.run_bind]
                              rw [sim_qPrim P cImpl]
                              simp only [primImpl, PTag.enc, PTag.dec, seSpkSk, Expr.eval,
                                Env.get, ActiveSpk.toV, pure_bind]
                              rw [sim_qPrim P cImpl]
                              simp only [primImpl, PTag.enc, PTag.dec, peSec, Expr.eval,
                                Env.get, ActivePrin.toV, pure_bind]
                              rw [sim_qPrim P cImpl]
                              simp only [primImpl, PTag.enc, PTag.dec, Expr.eval,
                                Env.get, pure_bind]
                              refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
                                (a₂ := pure (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none, s₀)) (by
                                cases isOpk with
                                | false =>
                                    simp [Comp.eval, Expr.eval, simulateQ_pure]
                                | true =>
                                    simp only [↓reduceIte, Comp.eval, simulateQ_bind, StateT.run_bind]
                                    rw [sim_qPrim P cImpl]
                                    simp [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get,
                                      oeOpkSk, ActiveOpk.toV, simulateQ_pure, StateT.run_pure]))) ?_
                              rw [pure_bind]
                              have hBne : ∀ (a b : Bytes), (!(a == b)) = (a != b) := fun _ _ => rfl
                              have hZero32 : ∀ {Δ} (ρ : Env Δ), (eZero32 : Expr pqAtomicOps Δ (PB 32)).eval ρ = List.replicate 32 0 := fun _ => rfl
                              have hDh4 : (if isOpk = true then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true
                                  (fun d => d != List.replicate 32 0) =
                                  (if isOpk then P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0 else true) := by
                                cases isOpk <;> rfl
                              simp only [hZero32, hBne, Bool.and_assoc, hDh4]
                              cases hDh : ((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                  ((P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                   ((P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                    (if isOpk then P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0 else true)))) with
                              | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                  simulateQ_bind, StateT.run_bind, bind_assoc]
                                have hPlugU : ∀ {Δ} (ρ : Env Δ) stv bEv hv_ d1v d2v d3v d4v bE d1 d2 d3 d4?
                                    (fD : (Option drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
                                    (fL : (Option DRKey × List ActivePrfEntry) × σ → ProbComp α),
                                    ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
                                    ρ.get bEv = bE.toV → ρ.get hv_ = hdrV hdr →
                                    ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
                                    bE.revSlots.length ≤ activeMSend S b →
                                    (∀ res rem' s₁, remChal - decAmt ≤ rem' →
                                      (res.1 = none → res.2.length ≤ st.prfCache.length) →
                                      (∀ dk, res.1 = some dk → res.2.length ≤ st.prfCache.length + 1) →
                                      fD ((res.1.map drKeyV, (rem', res.2.map activePrfEntryToV)), s₁) =
                                        fL (res, s₁)) →
                                    ((simulateQ (chalFullImpl P cImpl) ((decPlugDSL stv bEv hv_ d1v d2v d3v d4v).eval ρ)).run s₀ >>= fD) =
                                    ((decPlugLean st bE hdr d1 d2 d3 d4?).run s₀ >>= fL) :=
                                  fun ρ stv bEv hv_ d1v d2v d3v d4v bE d1 d2 d3 d4? fD fL h1 h2 h3 h4 h5 h6 h7 h8 hk =>
                                    hPlug ρ stv bEv hv_ d1v d2v d3v d4v bE d1 d2 d3 d4?
                                      (fun a b => fD (a, b)) (fun a b => fL (a, b)) h1 h2 h3 h4 h5 h6 h7 h8 hk
                                apply hPlugU
                                · rfl
                                · rfl
                                · rfl
                                · rfl
                                · rfl
                                · rfl
                                · rfl
                                · exact hbSlots
                                intro res rem' s₁ hRem' hPrfNone hPrfSome
                                rcases res with ⟨dk?, prfCache'⟩
                                cases dk? with
                                | none =>
                                    have hInvN : CoreCapInv S b { st with prfCache := prfCache' }
                                        (onCnt + 1) :=
                                      { hInc with prfLe := le_trans (hPrfNone rfl) hInv.prfLe }
                                    simp only [Option.map_none, rNone, mkState, Expr.eval,
                                      Env.get, keyIndRdec, stSess, stCtrl,
                                      stInitSess, stRespSess, stSecb, stBStar,
                                      stSStar, stChalIn, stCtrs, stSpkCnt, stSendCnt]
                                    exact hCont .noneResp { st with prfCache := prfCache' }
                                      rem' s₁ hInvN le_rfl (Nat.le_succ _) hRem'
                                | some dk =>
                                    let opkP8? := if isOpk then some oEntry.opkPkP8 else none
                                    let pKeys : ActivePKeys :=
                                      { ikAP8 := P.pow8 hdr.ikAPk, peerIkP8 := kEntry.ikAPkP8,
                                        peerSpkP8 := bEntry.spkPkP8, peerOpkP8? := opkP8?,
                                        ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk,
                                        kemCt := hdr.kemCt }
                                    simp only [Option.map_some, Expr.eval, Env.get, simulateQ_bind,
                                      StateT.run_bind, StateT.run_lift, simulateQ_pure,
                                      StateT.run_pure, oeOpkPkP8, peIkP8,
                                      seSpkPkP8, sePqPk, ActiveOpk.toV, stInitSess, stSess]
                                    refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
                                      (a₂ := (match st.sessions.find? fun s => s.pKeys == pKeys with
                                        | none => sampleDRKey96
                                        | some s => pure s.drKeyRand) >>= fun drk => pure (drKeyV drk, s₁)) (by
                                      have hFindS : ∀ {Γ} (env : Env Γ) (pkV : partnerKeysT.denote), pkV = pKeys.toV →
                                          (((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)).find? fun sV =>
                                            (ePartnerKeysEq (isPKeys (.var .zero)) (wkE (.var .zero))).eval
                                              (.cons (t := initSessT S) sV (.cons (t := partnerKeysT) pkV env))) =
                                          (st.sessions.find? fun s => s.pKeys == pKeys).map ActiveInitSess.toV := by
                                        intro Γ env pkV hPK
                                        rw [List.take_of_length_le (by simpa using hLenI), list_find?_map]
                                        congr 1; congr 1; funext s
                                        exact ePartnerKeysEq_eval _ _ _ s.pKeys pKeys
                                          (by simp [isPKeys, Expr.eval, Env.get, ActiveInitSess.toV])
                                          (by rw [wkE_eval]; exact hPK)
                                      rw [hFindS]
                                      · cases st.sessions.find? fun s => s.pKeys == pKeys with
                                        | none => exact sim_sampDRKey96 P cImpl _ s₁
                                        | some s => simp [isDkRand, Expr.eval, Env.get,
                                            ActiveInitSess.toV, simulateQ_pure, StateT.run_pure]
                                      · rfl))) ?_
                                    simp only [bind_assoc, pure_bind]
                                    congr 1; funext drKeyRand
                                    rw [eFindHonestPrin_eval (activeMId S b) _ _ _ st.principals rfl hLenP]
                                    simp only [Option.isSome_map]
                                    let opks' :=
                                      if isOpk then
                                        st.opkEntries.map fun (idx, o) =>
                                          if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o)
                                      else st.opkEntries
                                    have hOpksFst : opks'.map Prod.fst = st.opkEntries.map Prod.fst := by
                                      cases isOpk with
                                      | false => rfl
                                      | true =>
                                          simp only [opks', ↓reduceIte, List.map_map]
                                          congr 1; funext ⟨idx, o⟩
                                          dsimp only [Function.comp_def]
                                          cases idx == (k.val, j.val, ol) <;> rfl
                                    have hInvR : CoreCapInv S b
                                        { st with
                                          opkEntries := opks',
                                          respSessions :=
                                            { sid,
                                              senderHon := (activeFindHonestPrin st.principals (P.pow8 hdr.ikAPk)).isSome,
                                              tested := false, revealed := false, pKeys,
                                              drKeyReal := dk, drKeyRand } :: st.respSessions,
                                          usedRecvOPK := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK,
                                          usedRecvNoOPK := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK,
                                          seenTriples := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenTriples,
                                          recvCnt := st.recvCnt + 1, prfCache := prfCache' } (onCnt + 1) := by
                                      have hPL := hPrfSome dk rfl
                                      have hOLen : opks'.length = st.opkEntries.length := by
                                        cases isOpk <;> simp [opks']
                                      exact {
                                        hInc with
                                        opksLe := by rw [hOLen]; have := hInv.opksLe; omega,
                                        opksLt := fun p hp => by
                                          cases isOpk with
                                          | false => exact hInv.opksLt p hp
                                          | true =>
                                              simp only [opks', ↓reduceIte, List.mem_map] at hp
                                              rcases hp with ⟨⟨idx, o⟩, hMem, rfl⟩
                                              have h := hInv.opksLt (idx, o) hMem
                                              cases idx == (k.val, j.val, ol) <;> exact h,
                                        opksNd := hOpksFst ▸ hInv.opksNd,
                                        recvEq := by simp [hInv.recvEq],
                                        uOpkLe := by cases isOpk <;> simp <;> have := hInv.uOpkLe <;> omega,
                                        uNoOpkLe := by cases isOpk <;> simp <;> have := hInv.uNoOpkLe <;> omega,
                                        seenLe := by simp; have := hInv.seenLe; omega,
                                        srLeOn := by dsimp only; have := hInv.srLeOn; omega,
                                        prfLe := by dsimp only at hPL ⊢; have := hInv.prfLe; omega,
                                        recvLe := hRecv }
                                    have hOpksMap :
                                        (if isOpk = true then
                                          ((st.opkEntries.map fun p => (p.1, p.2.opkSk, p.2.opkPk, p.2.opkPkP8, p.2.consumed)).take (activeMOpk S b)).map fun x =>
                                            if (x.1 == (k.val, j.val, ol)) = true then
                                              (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, true))))
                                            else x
                                         else st.opkEntries.map fun p => (p.1, p.2.opkSk, p.2.opkPk, p.2.opkPkP8, p.2.consumed)) =
                                        opks'.map fun p => (p.1, p.2.toV) := by
                                      cases isOpk with
                                      | false => rfl
                                      | true =>
                                          simp only [↓reduceIte, opks',
                                            List.take_of_length_le (by simpa using hLenO :
                                              (st.opkEntries.map fun p => (p.1, p.2.opkSk, p.2.opkPk, p.2.opkPkP8, p.2.consumed)).length ≤ activeMOpk S b),
                                            List.map_map]
                                          congr 1; funext ⟨idx, o⟩
                                          simp only [Function.comp_def, ActiveOpk.toV]
                                          cases idx == (k.val, j.val, ol) <;> rfl
                                    have hDkOf : @drKeyOfV 0 Empty (@drKeyV 0 Empty dk) = dk := by cases dk; rfl
                                    cases hSHVal : (activeFindHonestPrin st.principals (P.pow8 hdr.ikAPk)).isSome with
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, rDrKey, mkState,
                                          hExprIte, Expr.eval, Env.get, keyIndRdec,
                                          stSess, stCtrl, stRespSess, stSecb, stBStar, stSStar,
                                          stChalIn, stCtrs, stSpkCnt, stSendCnt, eNat3Eq_eval,
                                          wkE_eval, oeOpkSk, oeOpkPk, hOpksMap]
                                        have hC := hCont (.drKeyResp dk) _ rem' s₁ hInvR le_rfl le_rfl hRem'
                                        cases isOpk <;>
                                          simpa [hSHVal, hDkOf, pKeys, opkP8?, opks', ActiveCoreState.toV,
                                            ActiveRespSess.toV, ActivePKeys.toV, ActivePrin.toV,
                                            ActiveSpk.toV] using hC
                                    | true =>
                                        simp only [↓reduceIte, rAcceptFresh, mkState,
                                          hExprIte, Expr.eval, Env.get, keyIndRdec,
                                          stSess, stCtrl, stRespSess, stSecb, stBStar, stSStar,
                                          stChalIn, stCtrs, stSpkCnt, stSendCnt, eNat3Eq_eval,
                                          wkE_eval, oeOpkSk, oeOpkPk, hOpksMap]
                                        have hC := hCont .acceptFreshResp _ rem' s₁ hInvR le_rfl le_rfl hRem'
                                        cases isOpk <;>
                                          simpa [hSHVal, pKeys, opkP8?, opks', ActiveCoreState.toV,
                                            ActiveRespSess.toV, ActivePKeys.toV, ActivePrin.toV,
                                            ActiveSpk.toV] using hC
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte,
                                  Expr.eval, Env.get, rNone, incOnState, incOnCtrl,
                                  stReplay, stCtrl, keyIndRdec,
                                  simulateQ_pure, StateT.run_pure, pure_bind]
                                exact hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe

set_option maxHeartbeats 800000 in
/-- Unified continuation-passing step congruence across all 14 `KeyIndQuery` arms. -/
private theorem sim_active_dispatch_step {C : ChallengerOracle} {σ α : Type}
    (S : Setup) (P : Primitives) (b : QueryBudget) (roMode allowRevealDh embedChal : Bool)
    (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (initPlugDSL : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (decPlugDSL : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))))
    (genKemLean : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (initPlugLean : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (decPlugLean : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal decAmt : Nat) (q : KeyIndQuery S) (s₀ : σ)
    (hInv : CoreCapInv S b st onCnt)
    (hOnLt : ∀ (_ : isKeyIndOnlineQuery (.inr q)), onCnt < activeMOn S b)
    (hSendLt : ∀ (_ : isKeyIndSendQuery (.inr q)), st.sendCnt < activeMSend S b)
    (hRecvLt : ∀ (_ : isKeyIndRecvQuery (.inr q)), st.recvCnt < activeMRecv S b)
    (hGenKem :
      (if embedChal then
         if st.spkCnt = bStar then
           (genChalSlotsLean P (activeMSend S b) chalIn.1 chalIn.2.1 chalIn.2.2 sStar >>= fun slots =>
             pure ((chalIn.1, ([], slots.map ActiveKemSlot.toV)), s₀))
         else
           (sampleKemKeyGen P >>= fun kp =>
            genNormalSlotsLean P (activeMSend S b) kp.1 >>= fun slots =>
              pure ((kp.1, (kp.2, slots.map ActiveKemSlot.toV)), s₀))
       else
         (sampleKemKeyGen P >>= fun kp =>
          genNormalSlotsLean P (activeMSend S b) kp.1 >>= fun slots =>
            pure ((kp.1, (kp.2, slots.map ActiveKemSlot.toV)), s₀))) =
      ((genKemLean st).run s₀ >>= fun ((pqPk, pqSk, slots), s₁) =>
        pure ((pqPk, (pqSk, slots.map ActiveKemSlot.toV)), s₁)))
    (hGenSlotsLen : ∀ p ∈ support ((genKemLean st).run s₀), p.1.2.2.length ≤ activeMSend S b)
    (contDSL : KeyIndResponse → (hndlStateT S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState S → σ → ProbComp α)
    (hCont : ∀ resp st' rem' s₁,
      let nextOn := if isKeyIndOnlineQuery (.inr q) then onCnt + 1 else onCnt
      CoreCapInv S b st' nextOn →
      st'.sendCnt ≤ st.sendCnt + (if isKeyIndSendQuery (.inr q) then 1 else 0) →
      st'.recvCnt ≤ st.recvCnt + (if isKeyIndRecvQuery (.inr q) then 1 else 0) →
      remChal - decAmt ≤ rem' →
      contDSL resp (st'.toV bStar sStar chalIn nextOn rem') s₁ = contLean resp st' s₁)
    (hInitPlug : ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
      (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
      (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
      (bu : PreKeyBundleInput) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
      (kD : Option (Bytes × drKeyT.denote × Nat × List prfCacheEntryT.denote) → σ → ProbComp α)
      (kL : Option (Bytes × DRKey × List ActivePrfEntry) → σ → ProbComp α),
      isKeyIndSendQuery (.inr q) →
      ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
      ρ.get buv = bundleV bu →
      ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
      (∀ res rem' s₁, remChal - decAmt ≤ rem' →
        (∀ ct dk c', res = some (ct, dk, c') → c'.length ≤ st.prfCache.length + 1) →
        kD (res.map fun (ct, dk, c') => (ct, (drKeyV dk, (rem', c'.map activePrfEntryToV)))) s₁ =
          kL res s₁) →
      ((simulateQ (chalFullImpl P cImpl) ((initPlugDSL stv buv d1v d2v d3v d4v).eval ρ)).run s₀ >>=
        fun p => kD p.1 p.2) =
      ((initPlugLean st bu d1 d2 d3 d4?).run s₀ >>= fun p => kL p.1 p.2))
    (hDecPlug : ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
      (stv : Var Δ (hndlStateT S)) (bEv : Var Δ spkEntryT) (hv_ : Var Δ hdrT)
      (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
      (bE : ActiveSpk) (hdr : HandshakeHdr) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
      (kD : (Option drKeyT.denote × Nat × List prfCacheEntryT.denote) → σ → ProbComp α)
      (kL : (Option DRKey × List ActivePrfEntry) → σ → ProbComp α),
      isKeyIndRecvQuery (.inr q) →
      ρ.get stv = st.toV bStar sStar chalIn onCnt remChal →
      ρ.get bEv = bE.toV →
      ρ.get hv_ = hdrV hdr →
      ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
      bE.revSlots.length ≤ activeMSend S b →
      (∀ res rem' s₁, remChal - decAmt ≤ rem' →
        (res.1 = none → res.2.length ≤ st.prfCache.length) →
        (∀ dk, res.1 = some dk → res.2.length ≤ st.prfCache.length + 1) →
        kD (res.1.map drKeyV, (rem', res.2.map activePrfEntryToV)) s₁ = kL res s₁) →
      ((simulateQ (chalFullImpl P cImpl) ((decPlugDSL stv bEv hv_ d1v d2v d3v d4v).eval ρ)).run s₀ >>=
        fun p => kD p.1 p.2) =
      ((decPlugLean st bE hdr d1 d2 d3 d4?).run s₀ >>= fun p => kL p.1 p.2)) :
    let handleC :=
      dispatchKeyIndQ S (.var (.succ .zero))
        (initPrinArm (C := C) S b)
        (corruptIKArm (C := C) S b)
        (genSpkArm (C := C) S b embedChal)
        (genOPKArm (C := C) S b)
        (initiateCoreC (C := C) S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
          (fun q => .fst q) (fun q => .snd (.snd q)) initPlugDSL)
        (initiateCoreC (C := C) S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
          (fun q => .fst q) (fun q => .snd (.snd q)) initPlugDSL)
        (acceptCoreC (C := C) S b true
          (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
          (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
          (fun q => .snd (.snd (.snd q))) decPlugDSL)
        (acceptCoreC (C := C) S b false
          (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
          (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
          (fun q => .snd (.snd (.snd q))) decPlugDSL)
        (testSessionArm (C := C) S b)
        (roQueryArm (C := C) S roMode)
        (revealDhSecretsArm (C := C) S b allowRevealDh)
        (revealSessionKeyArm (C := C) S b)
        (registerKeyArm (C := C) S b)
        (revealSpkSkArm (C := C) S b)
    ((simulateQ (chalFullImpl P cImpl)
        ((handlerImpl (C := pqKeyIndCodec S) handleC (.inr q)).run
          (st.toV bStar sStar chalIn onCnt remChal))).run s₀ >>=
      fun ((resp, stV'), s₁) => contDSL resp stV' s₁) =
    ((activeDispatch P roMode allowRevealDh genKemLean initPlugLean decPlugLean q st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  intro handleC
  have hLenP := hInv.prins_le_MId
  have hLenS := hInv.spks_le_MSpk
  have hLenO := hInv.opks_le_MOpk
  have hLenI : st.sessions.length ≤ activeMSend S b := hInv.sendEq ▸ hInv.sendLe
  have hLenR : st.respSessions.length ≤ activeMRecv S b := hInv.recvEq ▸ hInv.recvLe
  have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  change ((simulateQ (chalFullImpl P cImpl)
      (do let p ← handleC.eval (.cons (st.toV bStar sStar chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))
          pure (keyIndRdec p.1, p.2))).run s₀ >>=
    fun ((resp, stV'), s₁) => contDSL resp stV' s₁) = _
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  dsimp only [handleC]
  rw [dispatchKeyIndQ_eval]
  cases q with
  | initPrin u =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [initPrinArm, activeDispatch, guardOnline, bindV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stPrins, stKeys, ActiveCoreState.toV, hOn,
        decide_true, ↓reduceIte, eOr_eval, List.take_of_length_le (by simpa using hLenP :
          (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
        list_any_map, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, List.length_map]
      cases hHasU : st.principals.any fun p => p.1 == u.val with
      | true =>
          simp only [Bool.true_or, ↓reduceIte, Expr.eval, Env.get, rNone, incOnState,
            incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure,
            StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | false =>
          have hNotMem : u.val ∉ st.principals.map Prod.fst := by
            intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
            have : (st.principals.any fun p => p.1 == u.val) = true :=
              List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
            rw [hHasU] at this; exact Bool.false_ne_true this
          have hLtId : st.principals.length < activeMId S b :=
            Nat.lt_min.mpr ⟨lt_of_le_of_lt hInv.prinsLe hOn, by
              simpa using nodup_nat_lt_of_not_mem hInv.prinsNd (fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hInv.prinsLt p hp) u.isLt hNotMem⟩
          simp only [Bool.false_or, hLtId, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
          congr 1; funext sk
          rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          simp only [Expr.eval, Env.get, rInitPrin, mkState, keyIndRdec,
            pqAtomicOps, AtomicPureOp.eval, stKeys, stSess, stReplay, stCtrl, stSpks,
            stOpks, stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb,
            stBStar, stSStar, stChalIn, stCtrs, stPrfCache, stSpkCnt, stSendCnt, stRecvCnt,
            stRemChal, ActivePrin.toV, simulateQ_pure, StateT.run_pure, pure_bind]
          have hInv' : CoreCapInv S b
              { st with principals := (u.val, ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: st.principals }
              (onCnt + 1) :=
            { hInc with
              prinsLe := by simp; have := hInv.prinsLe; omega,
              prinsLt := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact u.isLt
                · exact hInv.prinsLt p hp',
              prinsNd := List.nodup_cons.mpr ⟨hNotMem, hInv.prinsNd⟩ }
          exact hCont _ _ remChal s₀ hInv' le_rfl le_rfl hRemLe
  | corruptIK u =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [corruptIKArm, activeDispatch, guardOnline, caseOptV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stPrins, stKeys, ActiveCoreState.toV,
        hOn, decide_true, ↓reduceIte, List.take_of_length_le (by simpa using hLenP :
          (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
        list_find?_map, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
      cases hFind : st.principals.find? fun p => p.1 == u.val with
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState, incOnCtrl,
            stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | some hit =>
          rcases hit with ⟨hIdx, hE⟩
          let prins' := st.principals.map fun (idx, e) =>
            if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
          have hMapP : ∀ (d : ∀ x : Nat × prinEntryT.denote, Decidable (x.1 = u.val)),
              (((st.principals.map fun p => (p.1, p.2.toV)).take (activeMId S b)).map fun x =>
                if @decide (x.1 = u.val) (d x) = true then (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, true))))
                else x) = prins'.map fun p => (p.1, p.2.toV) := by
            intro d
            rw [List.take_of_length_le (by simpa using hLenP), List.map_map, List.map_map]
            congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_def, ActivePrin.toV]
            by_cases hEq : idx = u.val <;> simp [hEq]
          have hFstP : prins'.map Prod.fst = st.principals.map Prod.fst := by
            simp only [prins', List.map_map]; congr 1; funext ⟨idx, e⟩
            dsimp only [Function.comp_def]; cases idx == u.val <;> rfl
          have hInv' : CoreCapInv S b { st with principals := prins' } (onCnt + 1) :=
            { hInc with
              prinsLe := by simp [prins']; have := hInv.prinsLe; omega,
              prinsLt := fun p hp => by
                simp only [prins', List.mem_map] at hp
                rcases hp with ⟨⟨idx, e⟩, hMem, rfl⟩
                have h := hInv.prinsLt (idx, e) hMem
                cases idx == u.val <;> exact h,
              prinsNd := hFstP ▸ hInv.prinsNd }
          simp only [Option.map_some, Expr.eval, Env.get, rCorr, mkState, keyIndRdec,
            peSec, peIk, peIkP8, wkE_eval, pqAtomicOps, AtomicPureOp.eval, stKeys,
            stSess, stReplay, stCtrl, stSpks, stOpks, stAdv, stInitSess, stRespSess,
            stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
            stPrfCache, stSpkCnt, stSendCnt, stRecvCnt, stRemChal, simulateQ_pure,
            StateT.run_pure, pure_bind]
          rw [hMapP]
          exact hCont _ { st with principals := prins' } remChal s₀ hInv' le_rfl le_rfl hRemLe
  | genSPK u j =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [genSpkArm, activeDispatch, guardOnline, caseOptV, bindV, letV, hv, HExt.wk,
        Comp.eval, Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stSpks, stSpkCnt,
        stPrins, stKeys, ActiveCoreState.toV, hOn, decide_true, ↓reduceIte, eOr_eval,
        List.take_of_length_le (by simpa using hLenS :
          (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
        list_any_map, eNat2Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
      cases hHasB : st.spkBundles.any fun p => p.1 == (u.val, j.val) with
      | true =>
          simp only [Bool.true_or, ↓reduceIte, Expr.eval, Env.get, rNone, incOnState,
            incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | false =>
          have hNotMem : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := by
            intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
            have : (st.spkBundles.any fun p => p.1 == (u.val, j.val)) = true :=
              List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
            rw [hHasB] at this; exact Bool.false_ne_true this
          have hLtSpk : st.spkCnt < activeMSpk S b :=
            Nat.lt_min.mpr ⟨lt_of_le_of_lt hInv.spkLeOn hOn, by
              rw [← hInv.spksEq]
              simpa [Setup.N_spk_tot] using nodup_nat2_lt_of_not_mem hInv.spksNd (fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hInv.spksLt p hp)
                ⟨u.isLt, j.isLt⟩ hNotMem⟩
          simp only [Bool.false_or, hLtSpk, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            List.take_of_length_le (by simpa using hLenP :
              (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
            list_find?_map]
          cases hFindU : st.principals.find? fun p => p.1 == u.val with
          | none =>
              simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
          | some uPair =>
              rcases uPair with ⟨uIdx, uEntry⟩
              simp only [Option.map_some, simulateQ_bind, StateT.run_bind, StateT.run_lift,
                bind_assoc, pure_bind]
              rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
              congr 1; funext spkSk
              rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
              rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
              rw [sim_sampRandom64 P cImpl]; simp only [bind_assoc, pure_bind]
              congr 1; funext rSpk
              rw [sim_qPrim P cImpl]
              simp only [primImpl, PTag.enc, PTag.dec, peSec, eEncodeEC1569_eval, Expr.eval,
                Env.get, ActivePrin.toV, pure_bind]
              refine Eq.trans (congrArg (· >>= _) (?_ : _ =
                  ((genKemLean st).run s₀ >>= fun ((pqPk, pqSk, slots), s₁) =>
                    pure ((pqPk, (pqSk, slots.map ActiveKemSlot.toV)), s₁)))) ?_
              · rw [← hGenKem]
                cases embedChal with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval,
                      simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
                    rw [sim_sampRandom64 P cImpl]; simp only [sampleKemKeyGen, bind_assoc, pure_bind]
                    congr 1; funext seed
                    rw [sim_qPrim P cImpl]
                    simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                    rw [sim_genNormalSlotsC P cImpl]; simp [Env.get, HExt.wk]
                | true =>
                    simp only [↓reduceIte, Comp.eval, Expr.eval, Env.get, stBStar, stCtrl]
                    by_cases hEqB : st.spkCnt = bStar
                    · simp only [hEqB, decide_true, ↓reduceIte,
                        Expr.eval, Env.get, stChalIn, stSStar, stCtrl,
                        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
                      rw [sim_genChalSlotsC P cImpl]
                      simp [wkV, eEmptyPb, pqOp, pqAtomicOps, AtomicPureOp.eval, Expr.eval,
                        Env.get, HExt.wk]
                    · simp only [hEqB, decide_false, Bool.false_eq_true, ↓reduceIte,
                        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
                        pure_bind]
                      rw [sim_sampRandom64 P cImpl]; simp only [sampleKemKeyGen, bind_assoc, pure_bind]
                      congr 1; funext seed
                      rw [sim_qPrim P cImpl]
                      simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
                      rw [sim_genNormalSlotsC P cImpl]; simp [Env.get, HExt.wk]
              simp only [bind_assoc, pure_bind]
              refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨pqPk, pqSk, slots⟩, s₁⟩ hMemG => ?_
              have hSLen : slots.length ≤ activeMSend S b := hGenSlotsLen _ hMemG
              rw [sim_sampRandom64 P cImpl]; simp only [bind_assoc, pure_bind]
              congr 1; funext rPq
              rw [sim_qPrim P cImpl]
              simp only [primImpl, PTag.enc, PTag.dec, eEncodeKEM1569_eval, Expr.eval,
                Env.get, pure_bind]
              have hInv' : CoreCapInv S b
                  { st with
                    spkBundles := ((u.val, j.val),
                      { bIdx := st.spkCnt, spkSk, spkPk := P.x25519Base spkSk,
                        spkPkP8 := P.pow8 (P.x25519Base spkSk), pqSk, pqPk,
                        revealed := false, revSlots := slots }) :: st.spkBundles,
                    spkCnt := st.spkCnt + 1 } (onCnt + 1) :=
                { hInc with
                  spksEq := by simp [hInv.spksEq],
                  spkLeOn := by dsimp only; have := hInv.spkLeOn; omega,
                  spksLt := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨u.isLt, j.isLt⟩
                    · exact hInv.spksLt p hp',
                  spksNd := List.nodup_cons.mpr ⟨hNotMem, hInv.spksNd⟩,
                  slotsLen := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hSLen
                    · exact hInv.slotsLen p hp' }
              simp only [Expr.eval, Env.get, rBundle, mkState, keyIndRdec, bundleOfV,
                peIk, eU32OfNat, pqOp, pqAtomicOps, AtomicPureOp.eval, stKeys, stSess,
                stReplay, stCtrl, stOpks, stAdv, stInitSess, stRespSess, stUsedOpk,
                stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs, stPrfCache,
                stSendCnt, stRecvCnt, stRemChal, ActiveSpk.toV, simulateQ_pure, StateT.run_pure,
                pure_bind]
              exact hCont _ _ remChal s₁ hInv' le_rfl le_rfl hRemLe
  | genOPK u j o =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [genOPKArm, activeDispatch, guardOnline, bindV, hv, HExt.wk, Comp.eval, Expr.eval,
        Env.get, stOnCnt, stCtrs, stCtrl, stOpks, stKeys, ActiveCoreState.toV, hOn, decide_true,
        ↓reduceIte, eOr_eval, List.take_of_length_le (by simpa using hLenO :
          (st.opkEntries.map fun p => (p.1, p.2.toV)).length ≤ activeMOpk S b),
        list_any_map, eNat3Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval,
        List.length_map]
      cases hHasO : st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) with
      | true =>
          simp only [Bool.true_or, ↓reduceIte, Expr.eval, Env.get, rNone, incOnState,
            incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | false =>
          have hNotMem : (u.val, j.val, o.val) ∉ st.opkEntries.map Prod.fst := by
            intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
            have : (st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val)) = true :=
              List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
            rw [hHasO] at this; exact Bool.false_ne_true this
          have hLtOpk : st.opkEntries.length < activeMOpk S b :=
            Nat.lt_min.mpr ⟨lt_of_le_of_lt hInv.opksLe hOn, by
              simpa [Setup.N_opk_tot, Setup.N_spk_tot] using
                nodup_nat3_lt_of_not_mem hInv.opksNd (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hInv.opksLt p hp)
                  ⟨u.isLt, j.isLt, o.isLt⟩ hNotMem⟩
          simp only [Bool.false_or, hLtOpk, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
          congr 1; funext sk
          rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
          have hInv' : CoreCapInv S b
              { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: st.opkEntries }
              (onCnt + 1) :=
            { hInc with
              opksLe := by simp; have := hInv.opksLe; omega,
              opksLt := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨u.isLt, j.isLt, o.isLt⟩
                · exact hInv.opksLt p hp',
              opksNd := List.nodup_cons.mpr ⟨hNotMem, hInv.opksNd⟩ }
          simp only [Expr.eval, Env.get, rPk, mkState, keyIndRdec,
            pqAtomicOps, AtomicPureOp.eval, stKeys, stSess, stReplay, stCtrl, stPrins, stSpks,
            stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb,
            stBStar, stSStar, stChalIn, stCtrs, stPrfCache, stSpkCnt, stSendCnt, stRecvCnt,
            stRemChal, ActiveOpk.toV, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont _ _ remChal s₀ hInv' le_rfl le_rfl hRemLe
  | initiateOPK u i bu =>
      exact sim_initiateCoreC (qT := .prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT))
        S P b true cImpl (.initiateOPK u i bu) (u, (i, bundleV bu))
        (.sendOPK u i) u bu _ _ _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        (fun _ _ h => by simp [Expr.eval, h]) (fun _ _ h => by simp [Expr.eval, h])
        initPlugDSL initPlugLean st bStar sStar chalIn onCnt remChal decAmt s₀ hInv
        (hOnLt trivial) (hSendLt trivial) contDSL contLean (fun resp st' rem' s₁ h1 h2 h3 h4 =>
          hCont resp st' rem' s₁ h1 (by simpa [isKeyIndSendQuery] using h2) (by simpa [isKeyIndRecvQuery] using h3) h4)
        (fun ρ stv buv d1v d2v d3v d4v d1 d2 d3 d4? kD kL h1 h2 h3 h4 h5 h6 hk =>
          hInitPlug ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL trivial h1 h2 h3 h4 h5 h6 hk)
  | initiateNoOPK u i bu =>
      exact sim_initiateCoreC (qT := .prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT))
        S P b false cImpl (.initiateNoOPK u i bu) (u, (i, bundleV bu))
        (.sendNoOPK u i) u bu _ _ _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        (fun _ _ h => by simp [Expr.eval, h]) (fun _ _ h => by simp [Expr.eval, h])
        initPlugDSL initPlugLean st bStar sStar chalIn onCnt remChal decAmt s₀ hInv
        (hOnLt trivial) (hSendLt trivial) contDSL contLean (fun resp st' rem' s₁ h1 h2 h3 h4 =>
          hCont resp st' rem' s₁ h1 (by simpa [isKeyIndSendQuery] using h2) (by simpa [isKeyIndRecvQuery] using h3) h4)
        (fun ρ stv buv d1v d2v d3v d4v d1 d2 d3 d4? kD kL h1 h2 h3 h4 h5 h6 hk =>
          hInitPlug ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL trivial h1 h2 h3 h4 h5 h6 hk)
  | acceptOPK k j o hdr =>
      exact sim_acceptCoreC (qT := .prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT)))
        S P b true cImpl (.acceptOPK k j o hdr) (k, (j, (o, hdrV hdr)))
        (.recvOPK k j o) k j o.val hdr _ _ _ _ _
        (fun _ _ h => by simp [Expr.eval, h, sidV])
        (fun _ _ h => by simp [Expr.eval, h]) (fun _ _ h => by simp [Expr.eval, h])
        (fun _ _ h => by simp [eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, Expr.eval, h])
        (fun _ _ h => by simp [Expr.eval, h])
        decPlugDSL decPlugLean st bStar sStar chalIn onCnt remChal decAmt s₀ hInv
        (hOnLt trivial) (hRecvLt trivial) contDSL contLean (fun resp st' rem' s₁ h1 h2 h3 h4 =>
          hCont resp st' rem' s₁ h1 (by simpa [isKeyIndSendQuery] using h2) (by simpa [isKeyIndRecvQuery] using h3) h4)
        (fun ρ stv bEv hv_ d1v d2v d3v d4v bE d1 d2 d3 d4? kD kL h1 h2 h3 h4 h5 h6 h7 h8 hk =>
          hDecPlug ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL trivial h1 h2 h3 h4 h5 h6 h7 h8 hk)
  | acceptNoOPK k j l hdr =>
      exact sim_acceptCoreC (qT := .prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT)))
        S P b false cImpl (.acceptNoOPK k j l hdr) (k, (j, (l, hdrV hdr)))
        (.recvNoOPK k j l) k j l.val hdr _ _ _ _ _
        (fun _ _ h => by simp [Expr.eval, h, sidV])
        (fun _ _ h => by simp [Expr.eval, h]) (fun _ _ h => by simp [Expr.eval, h])
        (fun _ _ h => by simp [eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, Expr.eval, h])
        (fun _ _ h => by simp [Expr.eval, h])
        decPlugDSL decPlugLean st bStar sStar chalIn onCnt remChal decAmt s₀ hInv
        (hOnLt trivial) (hRecvLt trivial) contDSL contLean (fun resp st' rem' s₁ h1 h2 h3 h4 =>
          hCont resp st' rem' s₁ h1 (by simpa [isKeyIndSendQuery] using h2) (by simpa [isKeyIndRecvQuery] using h3) h4)
        (fun ρ stv bEv hv_ d1v d2v d3v d4v bE d1 d2 d3 d4? kD kL h1 h2 h3 h4 h5 h6 h7 h8 hk =>
          hDecPlug ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL trivial h1 h2 h3 h4 h5 h6 h7 h8 hk)
  | testSession sid =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [testSessionArm, activeDispatch, guardOnline, caseOptV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stInitSess, stRespSess, stSess,
        ActiveCoreState.toV, hOn, decide_true, ↓reduceIte,
        List.take_of_length_le (by simpa using hLenI :
          (st.sessions.map ActiveInitSess.toV).length ≤ activeMSend S b),
        list_find?_map, eSidEq_eval, wkE_eval, isSid, ActiveInitSess.toV, sidOfV_sidV]
      cases hFindI : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [Option.map_some, Expr.eval, Env.get, isFresh, isTested, isRev,
            ActiveInitSess.toV]
          by_cases hOk : (e.fresh && !e.tested && !e.revealed) = true
          · have hOk' : (e.fresh && (!e.tested && !e.revealed)) = true := by simpa [Bool.and_assoc] using hOk
            rw [hOk, hOk']
            let init' := st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s
            have hMapI :
                (((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)).map fun x =>
                  if (sidOfV x.1.1 == sid) = true then
                    ((x.1.1, (x.1.2.1, (x.1.2.2.1, (x.1.2.2.2.1, (x.1.2.2.2.2.1, (true, x.1.2.2.2.2.2.2)))))), x.2)
                  else x) = init'.map ActiveInitSess.toV := by
              rw [List.take_of_length_le (by simpa using hLenI), List.map_map, List.map_map]
              congr 1; funext s; simp only [Function.comp_def, ActiveInitSess.toV, sidOfV_sidV]
              cases s.sid == sid <;> rfl
            have hInv' : CoreCapInv S b { st with sessions := init' } (onCnt + 1) :=
              { hInc with sendEq := by simp [init', hInv.sendEq] }
            have hDk : @drKeyOfV 0 Empty (if st.secb = true then @drKeyV 0 Empty e.drKeyReal else @drKeyV 0 Empty e.drKeyRand) =
                if st.secb = true then e.drKeyReal else e.drKeyRand := by
              cases st.secb <;> [cases e.drKeyRand; cases e.drKeyReal] <;> rfl
            simp only [↓reduceIte, Expr.eval, Env.get, rDrKey, mkState, keyIndRdec,
              isSpkHon, isOpkHon, isPqHon, isDkReal, isDkRand, eSidEq_eval,
              wkE_eval, stKeys, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv,
              stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar,
              stSStar, stChalIn, stCtrs, stPrfCache, stSpkCnt, stSendCnt, stRecvCnt,
              stRemChal, sidOfV_sidV,
              simulateQ_pure, StateT.run_pure, pure_bind, hMapI, hDk]
            exact hCont _ { st with sessions := init' } remChal s₀ hInv' le_rfl le_rfl hRemLe
          · have hF : (e.fresh && !e.tested && !e.revealed) = false := Bool.eq_false_iff.mpr hOk
            have hF' : (e.fresh && (!e.tested && !e.revealed)) = false := by simpa [Bool.and_assoc] using hF
            rw [hF, hF']
            simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, rNone,
              incOnState, incOnCtrl, stReplay, stCtrl, keyIndRdec,
              simulateQ_pure, StateT.run_pure, pure_bind]
            exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get,
            List.take_of_length_le (by simpa using hLenR :
              (st.respSessions.map ActiveRespSess.toV).length ≤ activeMRecv S b),
            list_find?_map, rsSid, ActiveRespSess.toV, sidOfV_sidV]
          cases hFindR : st.respSessions.find? fun r => r.sid == sid with
          | none =>
              simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
              exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
          | some r =>
              simp only [Option.map_some, Expr.eval, Env.get, rsSenderHon, rsTested,
                rsRev, ActiveRespSess.toV]
              by_cases hOk : (r.senderHon && !r.tested && !r.revealed) = true
              · have hOk' : (r.senderHon && (!r.tested && !r.revealed)) = true := by simpa [Bool.and_assoc] using hOk
                rw [hOk, hOk']
                let resp' := st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x
                have hMapR :
                    (((st.respSessions.map ActiveRespSess.toV).take (activeMRecv S b)).map fun x =>
                      if (sidOfV x.1.1 == sid) = true then ((x.1.1, (x.1.2.1, (true, x.1.2.2.2))), x.2)
                      else x) = resp'.map ActiveRespSess.toV := by
                  rw [List.take_of_length_le (by simpa using hLenR), List.map_map, List.map_map]
                  congr 1; funext x; simp only [Function.comp_def, ActiveRespSess.toV, sidOfV_sidV]
                  cases x.sid == sid <;> rfl
                have hInv' : CoreCapInv S b { st with respSessions := resp' } (onCnt + 1) :=
                  { hInc with recvEq := by simp [resp', hInv.recvEq] }
                have hDk : @drKeyOfV 0 Empty (if st.secb = true then @drKeyV 0 Empty r.drKeyReal else @drKeyV 0 Empty r.drKeyRand) =
                    if st.secb = true then r.drKeyReal else r.drKeyRand := by
                  cases st.secb <;> [cases r.drKeyRand; cases r.drKeyReal] <;> rfl
                simp only [↓reduceIte, Expr.eval, Env.get, rDrKey, mkState, keyIndRdec,
                  rsDkReal, rsDkRand, eSidEq_eval, wkE_eval, stKeys,
                  stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv,
                  stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
                  stPrfCache, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
                  sidOfV_sidV, simulateQ_pure,
                  StateT.run_pure, pure_bind, hMapR, hDk]
                exact hCont _ { st with respSessions := resp' } remChal s₀ hInv' le_rfl le_rfl hRemLe
              · have hF : (r.senderHon && !r.tested && !r.revealed) = false := Bool.eq_false_iff.mpr hOk
                have hF' : (r.senderHon && (!r.tested && !r.revealed)) = false := by simpa [Bool.and_assoc] using hF
                rw [hF, hF']
                simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, rNone,
                  incOnState, incOnCtrl, stReplay, stCtrl, keyIndRdec,
                  simulateQ_pure, StateT.run_pure, pure_bind]
                exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
  | roQuery sec =>
      cases roMode with
      | false =>
          simp only [roQueryArm, activeDispatch, Bool.false_eq_true, ↓reduceIte, Comp.eval,
            Expr.eval, rNone, hv, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInv le_rfl le_rfl hRemLe
      | true =>
          simp only [roQueryArm, activeDispatch, ↓reduceIte, bindV, Comp.eval, simulateQ_bind,
            StateT.run_bind]
          rw [sim_qPrim P cImpl]
          have hDk : @drKeyOfV 0 Empty (@drKeyV 0 Empty (P.hkdfDerive96 sec)) = P.hkdfDerive96 sec := by
            cases P.hkdfDerive96 sec; rfl
          simp only [primImpl, PTag.enc, PTag.dec, hv, Expr.eval, Env.get, HExt.wk, rDrKey,
            keyIndRdec, hDk, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont _ st remChal s₀ hInv le_rfl le_rfl hRemLe
  | revealDhSecrets =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      cases allowRevealDh with
      | false =>
          simp only [revealDhSecretsArm, activeDispatch, guardOnline, Bool.false_eq_true,
            ↓reduceIte, Comp.eval, Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV,
            hOn, decide_true, rNone, incOnState, incOnCtrl, stReplay, keyIndRdec, hv, HExt.wk,
            simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | true =>
          simp only [revealDhSecretsArm, activeDispatch, guardOnline, ↓reduceIte, Comp.eval,
            Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stPrins, stSpks, stOpks, stInitSess,
            stKeys, stSess, ActiveCoreState.toV, hOn, decide_true, rDhSecrets, incOnState,
            incOnCtrl, stReplay, keyIndRdec, hv, HExt.wk, peSec, seSpkSk, oeOpkSk, isEkSk,
            List.take_of_length_le (by simpa using hLenP :
              (st.principals.map fun p => (p.1, p.2.toV)).length ≤ activeMId S b),
            List.take_of_length_le (by simpa using hLenS :
              (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
            List.take_of_length_le (by simpa using hLenO :
              (st.opkEntries.map fun p => (p.1, p.2.toV)).length ≤ activeMOpk S b),
            List.take_of_length_le (by simpa using hLenI :
              (st.sessions.map ActiveInitSess.toV).length ≤ activeMSend S b),
            List.map_map, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont _ st remChal s₀ hInc le_rfl le_rfl hRemLe
  | revealSessionKey sid =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [revealSessionKeyArm, activeDispatch, guardOnline, caseOptV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stInitSess, stRespSess, stSess,
        ActiveCoreState.toV, hOn, decide_true, ↓reduceIte,
        List.take_of_length_le (by simpa using hLenI :
          (st.sessions.map ActiveInitSess.toV).length ≤ activeMSend S b),
        list_find?_map, eSidEq_eval, wkE_eval, isSid, ActiveInitSess.toV, sidOfV_sidV]
      cases hFindI : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [Option.map_some, Expr.eval, Env.get, isTested, ActiveInitSess.toV]
          cases hT : e.tested with
          | true =>
              simp only [↓reduceIte, Expr.eval, Env.get, rNone, incOnState, incOnCtrl,
                stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure,
                pure_bind]
              exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
          | false =>
              let init' := st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s
              have hMapI :
                  (((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)).map fun x =>
                    if (sidOfV x.1.1 == sid) = true then
                      ((x.1.1, (x.1.2.1, (x.1.2.2.1, (x.1.2.2.2.1, (x.1.2.2.2.2.1, (x.1.2.2.2.2.2.1, true)))))), x.2)
                    else x) = init'.map ActiveInitSess.toV := by
                rw [List.take_of_length_le (by simpa using hLenI), List.map_map, List.map_map]
                congr 1; funext s; simp only [Function.comp_def, ActiveInitSess.toV, sidOfV_sidV]
                cases s.sid == sid <;> rfl
              have hInv' : CoreCapInv S b { st with sessions := init' } (onCnt + 1) :=
                { hInc with sendEq := by simp [init', hInv.sendEq] }
              have hDk : @drKeyOfV 0 Empty (@drKeyV 0 Empty e.drKeyReal) = e.drKeyReal := by cases e.drKeyReal; rfl
              simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, rDrKey,
                mkState, keyIndRdec, isFresh, isSpkHon, isOpkHon, isPqHon,
                isDkReal, eSidEq_eval, wkE_eval, stKeys, stReplay, stCtrl, stPrins, stSpks,
                stOpks, stAdv, stUsedOpk, stUsedNoOpk, stSeenTriples,
                stSecb, stBStar, stSStar, stChalIn, stCtrs, stPrfCache, stSpkCnt,
                stSendCnt, stRecvCnt, stRemChal,
                sidOfV_sidV, simulateQ_pure, StateT.run_pure, pure_bind,
                hMapI, hDk]
              exact hCont _ { st with sessions := init' } remChal s₀ hInv' le_rfl le_rfl hRemLe
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get,
            List.take_of_length_le (by simpa using hLenR :
              (st.respSessions.map ActiveRespSess.toV).length ≤ activeMRecv S b),
            list_find?_map, rsSid, ActiveRespSess.toV, sidOfV_sidV]
          cases hFindR : st.respSessions.find? fun r => r.sid == sid with
          | none =>
              simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState,
                incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure,
                StateT.run_pure, pure_bind]
              exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
          | some r =>
              simp only [Option.map_some, Expr.eval, Env.get, rsTested, ActiveRespSess.toV]
              cases hT : r.tested with
              | true =>
                  simp only [↓reduceIte, Expr.eval, Env.get, rNone, incOnState,
                    incOnCtrl, stReplay, stCtrl, keyIndRdec, simulateQ_pure,
                    StateT.run_pure, pure_bind]
                  exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
              | false =>
                  let resp' := st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x
                  have hMapR :
                      (((st.respSessions.map ActiveRespSess.toV).take (activeMRecv S b)).map fun x =>
                        if (sidOfV x.1.1 == sid) = true then ((x.1.1, (x.1.2.1, (x.1.2.2.1, true))), x.2)
                        else x) = resp'.map ActiveRespSess.toV := by
                    rw [List.take_of_length_le (by simpa using hLenR), List.map_map, List.map_map]
                    congr 1; funext x; simp only [Function.comp_def, ActiveRespSess.toV, sidOfV_sidV]
                    cases x.sid == sid <;> rfl
                  have hInv' : CoreCapInv S b { st with respSessions := resp' } (onCnt + 1) :=
                    { hInc with recvEq := by simp [resp', hInv.recvEq] }
                  have hDk : @drKeyOfV 0 Empty (@drKeyV 0 Empty r.drKeyReal) = r.drKeyReal := by cases r.drKeyReal; rfl
                  simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, rDrKey,
                    mkState, keyIndRdec, rsSenderHon, rsDkReal, eSidEq_eval,
                    wkE_eval, stKeys, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv,
                    stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar,
                    stSStar, stChalIn, stCtrs, stPrfCache, stSpkCnt, stSendCnt, stRecvCnt,
                    stRemChal, sidOfV_sidV,
                    simulateQ_pure, StateT.run_pure, pure_bind, hMapR, hDk]
                  exact hCont _ { st with respSessions := resp' } remChal s₀ hInv' le_rfl le_rfl hRemLe
  | registerKey sk =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [registerKeyArm, activeDispatch, guardOnline, bindV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV, hOn, decide_true,
        ↓reduceIte, ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval]
      by_cases hLen : sk.length = 32
      · simp only [hLen, decide_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
        rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
        rw [sim_qPrim P cImpl]; simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind]
        have hInv' : CoreCapInv S b { st with advKeysP8 := P.pow8 (P.x25519Base sk) :: st.advKeysP8 } (onCnt + 1) :=
          { hInc with advLe := by simp; have := hInv.advLe; omega }
        simp only [Expr.eval, Env.get, rPk, mkState, keyIndRdec, stKeys, stSess,
          stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess, stUsedOpk,
          stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs, stPrfCache,
          stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
          simulateQ_pure, StateT.run_pure, pure_bind]
        exact hCont _ _ remChal s₀ hInv' le_rfl le_rfl hRemLe
      · simp only [hLen, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
          Expr.eval, Env.get, rNone, incOnState, incOnCtrl, stReplay, stCtrl,
          keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
  | revealSpkSk u j =>
      have hOn : onCnt < activeMOn S b := hOnLt trivial
      have hInc : CoreCapInv S b st (onCnt + 1) := hInv.incOn hOn
      simp only [revealSpkSkArm, activeDispatch, guardOnline, caseOptV, hv, HExt.wk, Comp.eval,
        Expr.eval, Env.get, stOnCnt, stCtrs, stCtrl, stSpks, stKeys, ActiveCoreState.toV, hOn,
        decide_true, ↓reduceIte, List.take_of_length_le (by simpa using hLenS :
          (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
        list_find?_map, eNat2Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
      cases hFind : st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get, rNone, incOnState, incOnCtrl,
            stReplay, stCtrl, keyIndRdec, simulateQ_pure, StateT.run_pure,
            pure_bind]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | some hit =>
          rcases hit with ⟨hKey, hB⟩
          let spks' := st.spkBundles.map fun (idx, bE) =>
            if idx == (u.val, j.val) then (idx, { bE with revealed := true }) else (idx, bE)
          have hMapS :
              (((st.spkBundles.map fun p => (p.1, p.2.toV)).take (activeMSpk S b)).map fun x =>
                if (x.1 == (u.val, j.val)) = true then
                  (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, (true, x.2.2.2.2.2)))))
                else x) = spks'.map fun p => (p.1, p.2.toV) := by
            rw [List.take_of_length_le (by simpa using hLenS), List.map_map, List.map_map]
            congr 1; funext ⟨idx, bE⟩; dsimp only [Function.comp_def, ActiveSpk.toV]
            cases idx == (u.val, j.val) <;> rfl
          have hFstS : spks'.map Prod.fst = st.spkBundles.map Prod.fst := by
            simp only [spks', List.map_map]; congr 1; funext ⟨idx, bE⟩
            dsimp only [Function.comp_def]; cases idx == (u.val, j.val) <;> rfl
          have hInv' : CoreCapInv S b { st with spkBundles := spks' } (onCnt + 1) :=
            { hInc with
              spksEq := by simp [spks', hInv.spksEq],
              spksLt := fun p hp => by
                simp only [spks', List.mem_map] at hp
                rcases hp with ⟨⟨idx, bE⟩, hMem, rfl⟩
                have h := hInv.spksLt (idx, bE) hMem
                cases idx == (u.val, j.val) <;> exact h,
              spksNd := hFstS ▸ hInv.spksNd,
              slotsLen := fun p hp => by
                simp only [spks', List.mem_map] at hp
                rcases hp with ⟨⟨idx, bE⟩, hMem, rfl⟩
                have h := hInv.slotsLen (idx, bE) hMem
                cases idx == (u.val, j.val) <;> exact h }
          simp only [Option.map_some, Expr.eval, Env.get, rSpkSk, mkState, keyIndRdec,
            seSpkSk, sePqSk, sePqPk, seSlots, eNat2Eq_eval, wkE_eval, pqAtomicOps,
            AtomicPureOp.eval, stKeys, stSess, stReplay, stCtrl, stPrins, stOpks, stAdv,
            stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar,
            stChalIn, stCtrs, stPrfCache, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
            simulateQ_pure, StateT.run_pure, pure_bind]
          rw [hMapS]
          exact hCont _ { st with spkBundles := spks' } remChal s₀ hInv' le_rfl le_rfl hRemLe

/-- Joint uniform index sampling `(bStar ← sampleIndex M1; sStar ← sampleIndex M2)` equals
single uniform `k ← sampleFin (M1 * M2)` via `(k / M2, k % M2)` when `0 < M1` and `0 < M2`. -/
theorem evalDistEq_sampleIndex_prod {α : Type} {M1 M2 : Nat} (h1 : 0 < M1) (h2 : 0 < M2)
    (f : Nat → Nat → ProbComp α) :
    (do let bStar ← sampleIndex M1; let sStar ← sampleIndex M2; f bStar sStar) =ᵈ
    (letI : NeZero (M1 * M2) := ⟨Nat.ne_of_gt (Nat.mul_pos h1 h2)⟩
     do let k ← sampleFin (M1 * M2); f (k.val / M2) (k.val % M2)) := by
  have : NeZero M1 := ⟨Nat.ne_of_gt h1⟩
  have : NeZero M2 := ⟨Nat.ne_of_gt h2⟩
  have : NeZero (M1 * M2) := ⟨Nat.ne_of_gt (Nat.mul_pos h1 h2)⟩
  let : MeasurableSpace α := ⊤
  let : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  apply EvalDistEq.of_evalDist_eq
  ext s hs
  simp only [sampleIndex, sampleFin, h1, h2, ↓reduceDIte, bind_assoc, pure_bind]
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  have hL : ∀ b : Fin M1,
      𝒟[($ᵗ Fin M2 : ProbComp (Fin M2)) >>= fun x => f b.val x.val] s =
        ∑ x : Fin M2, (M2 : ℝ≥0∞)⁻¹ * 𝒟[f b.val x.val] s := fun b => by
    rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      MeasureTheory.lintegral_fintype]
    congr 1; funext x; simp [Fintype.card_fin, mul_comm]
  simp only [hL]
  have hCard1 : ∀ b : Fin M1, 𝒟[($ᵗ Fin M1 : ProbComp (Fin M1))] {b} = (M1 : ℝ≥0∞)⁻¹ := fun b => by
    simp [Fintype.card_fin]
  have hCard12 : ∀ k : Fin (M1 * M2),
      𝒟[($ᵗ Fin (M1 * M2) : ProbComp (Fin (M1 * M2)))] {k} = ((M1 * M2 : Nat) : ℝ≥0∞)⁻¹ := fun k => by
    simp [Fintype.card_fin]
  simp_rw [hCard1, hCard12, Finset.sum_mul]
  rw [← Finset.sum_product']
  let e : Fin M1 × Fin M2 ≃ Fin (M1 * M2) :=
    { toFun := fun p => ⟨p.1.val * M2 + p.2.val, by
        have h1' := p.1.isLt; have h2' := p.2.isLt
        calc p.1.val * M2 + p.2.val < p.1.val * M2 + M2 := Nat.add_lt_add_left h2' _
          _ = (p.1.val + 1) * M2 := by ring
          _ ≤ M1 * M2 := Nat.mul_le_mul_right M2 h1'⟩
      invFun := fun k => (⟨k.val / M2, Nat.div_lt_of_lt_mul (Nat.mul_comm M1 M2 ▸ k.isLt)⟩,
        ⟨k.val % M2, Nat.mod_lt _ h2⟩)
      left_inv := fun ⟨b, x⟩ => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt x.isLt, Nat.add_zero]))
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]))
      right_inv := fun k => Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]) }
  refine Fintype.sum_equiv e _ _ fun ⟨b, x⟩ => ?_
  have hDiv : (e (b, x)).val / M2 = b.val := by
    change (b.val * M2 + x.val) / M2 = b.val
    rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hMod : (e (b, x)).val % M2 = x.val := by
    change (b.val * M2 + x.val) % M2 = x.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  rw [hDiv, hMod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne M1)))
    (Or.inl (ENNReal.natCast_ne_top M1))]
  ring

private theorem simulateQ_sum_eq_stateT_unit {ιC : Type} {SC : OracleSpec ιC} {α : Type}
    (P : Primitives) (cImpl : QueryImpl SC ProbComp)
    (m : OracleComp (PrimBaseSpec + SC) α) :
    simulateQ (primBaseImpl P + cImpl) m =
      Prod.fst <$> (simulateQ (chalFullImpl P (fun q => StateT.lift (cImpl q))) m).run () := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [StateT.run_pure]
  | query_bind q k ih =>
      simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
      cases q with
      | inl pq =>
          change primBaseImpl P pq >>= (fun a => simulateQ (primBaseImpl P + cImpl) (k a)) =
            (primBaseImpl P pq >>= fun a => pure (a, ())) >>=
              fun p => Prod.fst <$> (simulateQ (chalFullImpl P (fun q => StateT.lift (cImpl q))) (k p.1)).run p.2
          rw [bind_assoc]
          congr 1; funext a
          rw [pure_bind]
          exact ih a
      | inr cq =>
          change cImpl cq >>= (fun a => simulateQ (primBaseImpl P + cImpl) (k a)) =
            (cImpl cq >>= fun a => pure (a, ())) >>=
              fun p => Prod.fst <$> (simulateQ (chalFullImpl P (fun q => StateT.lift (cImpl q))) (k p.1)).run p.2
          rw [bind_assoc]
          congr 1; funext a
          rw [pure_bind]
          exact ih a

theorem activeInitiateCore_preserves_secb {S : Setup} {σ : Type} {P : Primitives}
    {isOpk : Bool} {sid : SessionId S} {u : Fin S.N_id} {bu : PreKeyBundleInput}
    {initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))}
    {st : ActiveCoreState S} {s₀ : σ} {res : (KeyIndResponse × ActiveCoreState S) × σ}
    (h : res ∈ support ((activeInitiateCore P isOpk sid u bu initPlug st).run s₀)) :
    res.1.2.secb = st.secb := by
  dsimp only [activeInitiateCore] at h
  cases hPre : ((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
      ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == kyberPkLen) &&
        match bu.opkB? with | none => true | some (_, opk) => opk.length == 32) &&
      !st.sessions.any fun s => s.sid == sid) with
  | false =>
      simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h
      rw [h]
  | true =>
      simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hU : st.principals.find? fun p => p.1 == u.val with
      | none =>
          simp only [hU, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
      | some uPair =>
          simp only [hU] at h
          cases hK : activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
              (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) with
          | false =>
              simp only [hK, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h
              rw [h]
          | true =>
              simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hSig : (P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                  (encodeEC bu.spkB) bu.spkSig &&
                P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                  (encodeKEM bu.pqspkB) bu.pqspkSig) with
              | false =>
                  simp only [hSig, Bool.not_false, ↓reduceIte, StateT.run_pure,
                    mem_support_pure_iff] at h
                  rw [h]
              | true =>
                  simp only [hSig, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_bind, StateT.run_lift, mem_support_bind_iff,
                    mem_support_pure_iff] at h
                  rcases h with ⟨⟨ek, _⟩, _, ⟨rPlug, s₁⟩, _, hRest⟩
                  cases rPlug with
                  | none =>
                      simp only [StateT.run_pure, mem_support_pure_iff] at hRest; rw [hRest]
                  | some triple =>
                      cases hFindR : st.respSessions.find? fun r =>
                          ({ ikAP8 := uPair.2.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                             peerSpkP8 := P.pow8 bu.spkB,
                             peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                             ekAPk := P.x25519Base ek, peerPqspk := bu.pqspkB,
                             kemCt := triple.1 } : ActivePKeys) == r.pKeys with
                      | none =>
                          simp only [hFindR, StateT.run_bind, StateT.run_lift,
                            mem_support_bind_iff, mem_support_pure_iff] at hRest
                          rcases hRest with ⟨⟨drk, _⟩, _, hFinal⟩
                          cases hH : activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                          | none =>
                              simp only [hH, StateT.run_pure, mem_support_pure_iff] at hFinal; rw [hFinal]
                          | some _ =>
                              simp only [hH, StateT.run_pure, mem_support_pure_iff] at hFinal; rw [hFinal]
                      | some r =>
                          simp only [hFindR, StateT.run_bind, StateT.run_lift,
                            mem_support_bind_iff, mem_support_pure_iff] at hRest
                          rcases hRest with ⟨⟨drk, _⟩, _, hFinal⟩
                          cases hH : activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                          | none =>
                              simp only [hH, StateT.run_pure, mem_support_pure_iff] at hFinal; rw [hFinal]
                          | some _ =>
                              simp only [hH, StateT.run_pure, mem_support_pure_iff] at hFinal; rw [hFinal]

theorem activeAcceptCore_preserves_secb {S : Setup} {σ : Type} {P : Primitives}
    {isOpk : Bool} {sid : SessionId S} {k : Fin S.N_id} {j : Fin S.N_recv} {ol : Nat}
    {hdr : HandshakeHdr}
    {decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry)}
    {st : ActiveCoreState S} {s₀ : σ} {res : (KeyIndResponse × ActiveCoreState S) × σ}
    (h : res ∈ support ((activeAcceptCore P isOpk sid k j ol hdr decPlug st).run s₀)) :
    res.1.2.secb = st.secb := by
  dsimp only [activeAcceptCore] at h
  cases hPre : (((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == kyberCtLen)) &&
     (if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
      else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol))) with
  | false =>
      simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h
      rw [h]
  | true =>
      simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hS : activeKoskSenderOk st.principals st.advKeysP8 (P.pow8 hdr.ikAPk) with
      | false =>
          simp only [hS, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h
          rw [h]
      | true =>
          simp only [hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hK : st.principals.find? fun p => p.1 == k.val with
          | none =>
              simp only [hK, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
          | some kPair =>
              simp only [hK] at h
              cases hB : st.spkBundles.find? fun p => p.1 == (k.val, j.val) with
              | none =>
                  simp only [hB, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
              | some bPair =>
                  simp only [hB] at h
                  cases hO : (if isOpk then
                      match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
                      | none => none
                      | some (_, o) => if o.consumed then none else some o
                    else some ⟨[], [], [], false⟩) with
                  | none =>
                      simp only [hO, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
                  | some oEntry =>
                      simp only [hO] at h
                      cases hRep : (!st.seenTriples.any fun t =>
                          t.1 == k.val && t.2.1 == hdr.pqspkId &&
                            t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) with
                      | false =>
                          simp only [hRep, Bool.not_false, ↓reduceIte, StateT.run_pure,
                            mem_support_pure_iff] at h
                          rw [h]
                      | true =>
                          simp only [hRep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          cases hCan : P.isCanonical hdr.ekAPk with
                          | false =>
                              simp only [hCan, Bool.not_false, ↓reduceIte, StateT.run_pure,
                                mem_support_pure_iff] at h
                              rw [h]
                          | true =>
                              simp only [hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                              cases hDh : ((P.x25519 bPair.2.spkSk hdr.ikAPk != List.replicate 32 0) &&
                                  (P.x25519 kPair.2.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
                                  (P.x25519 bPair.2.spkSk hdr.ekAPk != List.replicate 32 0) &&
                                  (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true
                                    (fun d4 => d4 != List.replicate 32 0)) with
                              | false =>
                                  simp only [hDh, Bool.not_false, ↓reduceIte, StateT.run_pure,
                                    mem_support_pure_iff] at h
                                  rw [h]
                              | true =>
                                  simp only [hDh, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    StateT.run_bind, mem_support_bind_iff] at h
                                  rcases h with ⟨⟨⟨dk?, prf'⟩, s₁⟩, _, hRest⟩
                                  cases dk? with
                                  | none =>
                                      simp only [StateT.run_pure, mem_support_pure_iff] at hRest
                                      rw [hRest]
                                  | some dk =>
                                      let pk : ActivePKeys :=
                                        { ikAP8 := P.pow8 hdr.ikAPk
                                          peerIkP8 := kPair.2.ikAPkP8
                                          peerSpkP8 := bPair.2.spkPkP8
                                          peerOpkP8? := if isOpk then some oEntry.opkPkP8 else none
                                          ekAPk := hdr.ekAPk
                                          peerPqspk := bPair.2.pqPk
                                          kemCt := hdr.kemCt }
                                      cases hFindI : st.sessions.find? (fun s => s.pKeys == pk) with
                                      | none =>
                                          simp only [pk, hFindI, StateT.run_bind, StateT.run_lift,
                                            mem_support_bind_iff, mem_support_pure_iff] at hRest
                                          rcases hRest with ⟨⟨drk, _⟩, _, hFinal⟩
                                          rw [hFinal]
                                      | some s =>
                                          simp only [pk, hFindI, StateT.run_bind, StateT.run_lift,
                                            mem_support_bind_iff, mem_support_pure_iff] at hRest
                                          rcases hRest with ⟨⟨drk, _⟩, _, hFinal⟩
                                          rw [hFinal]

theorem activeDispatch_preserves_secb {S : Setup} {σ : Type} {P : Primitives}
    {roMode allowRevealDh : Bool}
    {genKem : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)}
    {initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))}
    {decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry)}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {s₀ : σ}
    {res : (KeyIndResponse × ActiveCoreState S) × σ}
    (h : res ∈ support ((activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run s₀)) :
    res.1.2.secb = st.secb := by
  cases q with
  | initPrin u =>
      dsimp only [activeDispatch] at h
      split at h
      · simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, mem_support_bind_iff,
          mem_support_pure_iff] at h
        rcases h with ⟨⟨_, _⟩, _, hEq⟩; rw [hEq]
  | corruptIK u =>
      dsimp only [activeDispatch] at h
      split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | genSPK u j =>
      dsimp only [activeDispatch] at h
      cases hHas : st.spkBundles.any fun p => p.1 == (u.val, j.val) with
      | true =>
          simp only [hHas, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
      | false =>
          simp only [hHas, Bool.false_eq_true, ↓reduceIte] at h
          cases hU : st.principals.find? fun p => p.1 == u.val with
          | none =>
              simp only [hU, StateT.run_pure, mem_support_pure_iff] at h; rw [h]
          | some uPair =>
              simp only [hU, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                mem_support_bind_iff, mem_support_pure_iff] at h
              rcases h with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨⟨_, _, _⟩, _⟩, _, ⟨_, _⟩, _, hEq⟩
              rw [hEq]
  | genOPK u j o =>
      dsimp only [activeDispatch] at h
      split at h
      · simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, mem_support_bind_iff,
          mem_support_pure_iff] at h
        rcases h with ⟨⟨_, _⟩, _, hEq⟩; rw [hEq]
  | initiateOPK u i bu => exact activeInitiateCore_preserves_secb h
  | initiateNoOPK u i bu => exact activeInitiateCore_preserves_secb h
  | acceptOPK k j o hdr => exact activeAcceptCore_preserves_secb h
  | acceptNoOPK k j l hdr => exact activeAcceptCore_preserves_secb h
  | testSession sid =>
      dsimp only [activeDispatch] at h
      split at h
      · split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
      · split at h
        · simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]
        · split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | roQuery sec =>
      dsimp only [activeDispatch] at h
      split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | revealDhSecrets =>
      dsimp only [activeDispatch] at h
      split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | revealSessionKey sid =>
      dsimp only [activeDispatch] at h
      split at h
      · split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
      · split at h
        · simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]
        · split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | registerKey sk =>
      dsimp only [activeDispatch] at h
      split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
  | revealSpkSk u j =>
      dsimp only [activeDispatch] at h
      split at h <;> (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])

set_option maxHeartbeats 800000 in
/-- **Exact `evalDist` bridge for `dslKemCcaAdv` (`hndlKemCcaActiveRed`):**
for any `0 < activeMSpk S b`, `0 < activeMSend S b`, and `A : BoundedAdv (KeyIndAdversary S) b`,
`kemIndCcaExp P (dslKemCcaAdv ... A.1)` has the exact same distribution as uniformly sampling
`(bBit, k)` and running `activeKemChalRun`. -/
theorem evalDist_kemIndCcaExp_dslKemCcaAdv {S : Setup} {P : Primitives} {b : QueryBudget}
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    letI : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
    kemIndCcaExp P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) =ᵈ
      (do
        let bBit ← $ᵗ Bool
        let k ← sampleFin (activeMSpk S b * activeMSend S b)
        let z ← activeKemChalRun S P b roMode allowRevealDh hybridCheck A.1
          (k.val / activeMSend S b) (k.val % activeMSend S b) bBit
        pure (z == bBit)) := by
  let : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  -- Core inductive simulation equivalence for fixed challenge `(pkStar, skStar, ctStar, ssStar, bStar, sStar)`
  have hSim : ∀ (pkStar skStar ctStar ssStar : Bytes) (bStar sStar : Nat),
      let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
        if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
      let decImplS : QueryImpl kemCcaSpec (StateT Unit ProbComp) := fun q => StateT.lift (decImpl q)
      let dslImpl := handlerImpl (C := pqKeyIndCodec S) (hndlKemCcaHandleC S b roMode allowRevealDh)
      let finEval : (hndlStateT S).denote → Bool → OracleComp (PrimBaseSpec + kemCcaSpec) Bool :=
        fun stV' b' => (hndlFinishC (C := kemCcaOracle) S b hybridCheck).eval (.cons stV' (.cons b' .nil))
      let leanImpl := activeKemChalImpl (S := S) P (activeMSend S b) roMode allowRevealDh
        bStar sStar pkStar skStar ctStar ssStar
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot qSend qRecv : Nat)
        (st : ActiveCoreState S) (onCnt remChal : Nat),
        oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
        oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
        oa.IsQueryBoundP isKeyIndSendQuery qSend →
        oa.IsQueryBoundP isKeyIndRecvQuery qRecv →
        CoreCapInv S b st onCnt →
        onCnt + min qOn qTot ≤ activeMOn S b →
        st.sendCnt + min (min qOn qTot) qSend ≤ activeMSend S b →
        st.recvCnt + min (min qOn qTot) qRecv ≤ activeMRecv S b →
        min (min qOn qTot) qRecv ≤ remChal →
        (simulateQ (chalFullImpl P decImplS)
          (do
            let (b', stV') ← (simulateQ dslImpl oa).run
              (st.toV bStar sStar (pkStar, ctStar, ssStar) onCnt remChal)
            finEval stV' b')).run () =
        ((simulateQ leanImpl oa).run st >>= fun (b', finalSt) =>
          (if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) >>=
            fun out => pure (out, ())) := by
    intro pkStar skStar ctStar ssStar bStar sStar decImpl decImplS dslImpl finEval leanImpl oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro qOn qTot qSend qRecv st onCnt remChal _ _ _ _ hInv _ _ _ _
        rw [simulateQ_pure (impl := dslImpl), simulateQ_pure (impl := leanImpl),
          StateT.run_pure (m := OracleComp (PrimBaseSpec + kemCcaSpec)),
          StateT.run_pure (m := ProbComp), pure_bind, pure_bind]
        dsimp only [finEval, hndlFinishC, Comp.eval]
        rw [eAllTestedClean_eval hybridCheck (.var .zero)
          (.cons (st.toV bStar sStar (pkStar, ctStar, ssStar) onCnt remChal)
            (.cons (t := .bool) a .nil))
          st bStar sStar (pkStar, ctStar, ssStar) onCnt remChal rfl
          hInv.prins_le_MId hInv.spks_le_MSpk (hInv.sendEq ▸ hInv.sendLe)
          (hInv.recvEq ▸ hInv.recvLe)]
        cases activeAllTestedClean hybridCheck st with
        | false =>
            change (simulateQ (chalFullImpl P decImplS)
              ((sampBool (C := kemCcaOracle)).eval (.cons (st.toV bStar sStar (pkStar, ctStar, ssStar) onCnt remChal)
                (.cons (t := .bool) a .nil)))).run () = _
            simpa only [Bool.false_eq_true, ↓reduceIte] using sim_sampBool_kem P decImplS _ ()
        | true =>
            change (simulateQ (chalFullImpl P decImplS)
              (pure ((eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))).eval
                (.cons (st.toV bStar sStar (pkStar, ctStar, ssStar) onCnt remChal)
                  (.cons (t := .bool) a .nil))))).run () = _
            rw [eBoolEq_eval]
            simp only [Expr.eval, Env.get, stSecb, stCtrl, ActiveCoreState.toV,
              simulateQ_pure, StateT.run_pure, ↓reduceIte, pure_bind]
    | query_bind q k ih =>
        intro qOn qTot qSend qRecv st onCnt remChal hBOn hBTot hBSend hBRecv hInv hOnB hSendB hRecvB hRemB
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend hBRecv
        cases q with
        | inl u =>
            rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
              simulateQ_bind (impl := leanImpl), simulateQ_query (impl := leanImpl)]
            dsimp only [OracleQuery.input_query, OracleQuery.cont_query, dslImpl, handlerImpl,
              activeKemChalImpl, QueryImpl.add_apply_inl]
            rw [id_map, id_map, StateT.run_bind, StateT.run_bind]
            change ((simulateQ (chalFullImpl P decImplS)
              (((liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
                  OracleComp (PrimBaseSpec + kemCcaSpec) _) >>=
                fun v => (simulateQ dslImpl (k v)).run
                  (st.toV bStar sStar (pkStar, ctStar, ssStar) onCnt remChal)) >>= fun p =>
                finEval p.2 p.1)).run ()) =
              ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
                (simulateQ leanImpl (k v)).run st >>= fun x =>
                  (if activeAllTestedClean hybridCheck x.2 then pure (x.1 == x.2.secb) else $ᵗ Bool) >>=
                    fun out => pure (out, ()))
            rw [bind_assoc, simulateQ_bind, StateT.run_bind]
            have hF : (simulateQ (chalFullImpl P decImplS)
                (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))))).run () =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, ())) := rfl
            rw [hF, bind_assoc]
            congr 1; funext v
            rw [pure_bind]
            have hOn' := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at hOn'
            have hTot' := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hTot'
            have hSend' := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at hSend'
            have hRecv' := hBRecv.2 v; simp only [isKeyIndRecvQuery, ↓reduceIte] at hRecv'
            exact ih v qOn qTot qSend qRecv st onCnt remChal hOn' hTot' hSend' hRecv'
              hInv hOnB hSendB hRecvB hRemB
        | inr kq =>
            have hTotPos : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hOnLt : isKeyIndOnlineQuery (.inr kq) → onCnt < activeMOn S b := fun hO => by
              have hPos : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              omega
            have hSendLt : isKeyIndSendQuery (.inr kq) → st.sendCnt < activeMSend S b := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              omega
            have hRecvLt : isKeyIndRecvQuery (.inr kq) → st.recvCnt < activeMRecv S b := fun hR => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
              omega
            have hRemPos : isKeyIndRecvQuery (.inr kq) → 0 < remChal := fun hR => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
              omega
            let decAmt := if isKeyIndRecvQuery (.inr kq) then 1 else 0
            rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
              simulateQ_bind (impl := leanImpl), simulateQ_query (impl := leanImpl)]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              dslImpl, hndlKemCcaHandleC, StateT.run_bind, bind_assoc]
            have hStep := sim_active_dispatch_step (C := kemCcaOracle) (σ := Unit)
              S P b roMode allowRevealDh true decImplS
              (kemCcaInitPlug S b) (kemCcaDecPlug S b)
              (fun st' => do
                if st'.spkCnt == bStar then
                  let slots ← StateT.lift (genChalSlotsLean P (activeMSend S b) pkStar ctStar ssStar sStar)
                  return (pkStar, [], slots)
                else
                  let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
                  let slots ← StateT.lift (genNormalSlotsLean P (activeMSend S b) pqPk)
                  return (pqPk, pqSk, slots))
              (fun st' bu dh1 dh2 dh3 dh4? => do
                match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
                | none =>
                    let coins ← StateT.lift sampleBytes32
                    match P.kemEncaps bu.pqspkB coins with
                    | none => return none
                    | some (ss, ct) =>
                        return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
                | some (_, bE) =>
                    match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
                    | none => return none
                    | some slot =>
                        let ct := slot.ct
                        let ss := match activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx
                            (bStar * activeMSend S b + sStar + 1) ct with
                          | none => slot.ss0
                          | some hit => hit.randSs
                        return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache))
              (fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
                match activeFirstSlotBelow (activeMSend S b) bEntry.revSlots bEntry.bIdx
                    (bStar * activeMSend S b + sStar + 1) hdr.kemCt with
                | some hit =>
                    return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
                | none =>
                    let ss? :=
                      if bEntry.bIdx == bStar then
                        if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none
                        else P.kemDecaps skStar hdr.kemCt
                      else P.kemDecaps bEntry.pqSk hdr.kemCt
                    match ss? with
                    | none => return (none, st'.prfCache)
                    | some ss =>
                        return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache))
              st bStar sStar (pkStar, ctStar, ssStar) onCnt remChal decAmt kq ()
              hInv hOnLt hSendLt hRecvLt
              (by
                simp only [↓reduceIte, beq_iff_eq]
                by_cases hEq : st.spkCnt = bStar <;>
                  simp [hEq, StateT.run_bind, StateT.run_lift])
              (by
                intro p hp
                by_cases hEq : st.spkCnt = bStar
                · simp only [hEq, beq_self_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                    StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨⟨slots, _⟩, hS, rfl⟩
                  exact genChalSlotsLean_length_le (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS)
                · have hF : (st.spkCnt == bStar) = false := beq_false_of_ne hEq
                  simp only [hF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                    StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨⟨kp, _⟩, _, ⟨slots, _⟩, hS, rfl⟩
                  exact genNormalSlotsLean_length_le (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS))
              (fun resp stV' _ =>
                (simulateQ (chalFullImpl P decImplS)
                  (do
                    let (b', stV'') ← (simulateQ dslImpl (k resp)).run stV'
                    finEval stV'' b')).run ())
              (fun resp st' _ =>
                ((simulateQ leanImpl (k resp)).run st' >>= fun (b', finalSt) =>
                  (if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) >>=
                    fun out => pure (out, ())))
              (fun resp st' rem' _ hInv' hSendLe' hRecvLe' hRem' => by
                let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
                let qTot' := qTot - 1
                let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
                let qRecv' := if isKeyIndRecvQuery (.inr kq) then qRecv - 1 else qRecv
                have hBO' : (k resp).IsQueryBoundP isKeyIndOnlineQuery qOn' := hBOn.2 resp
                have hBT' : (k resp).IsQueryBoundP (fun q => isGameQuery q = true) qTot' := hBTot.2 resp
                have hBS' : (k resp).IsQueryBoundP isKeyIndSendQuery qSend' := hBSend.2 resp
                have hBR' : (k resp).IsQueryBoundP isKeyIndRecvQuery qRecv' := hBRecv.2 resp
                have hOnB' : (if isKeyIndOnlineQuery (.inr kq) then onCnt + 1 else onCnt) + min qOn' qTot' ≤ activeMOn S b := by
                  dsimp only [qOn', qTot']
                  by_cases hO : isKeyIndOnlineQuery (.inr kq)
                  · have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    simp only [hO, ↓reduceIte]; omega
                  · simp only [hO, ↓reduceIte]; omega
                have hSendB' : st'.sendCnt + min (min qOn' qTot') qSend' ≤ activeMSend S b := by
                  dsimp only [qOn', qTot', qSend']
                  by_cases hS : isKeyIndSendQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
                    simp only [hO, hS, ↓reduceIte] at hSendLe' ⊢; omega
                  · simp only [hS, ↓reduceIte] at hSendLe' ⊢
                    by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                have hRecvB' : st'.recvCnt + min (min qOn' qTot') qRecv' ≤ activeMRecv S b := by
                  dsimp only [qOn', qTot', qRecv']
                  by_cases hR : isKeyIndRecvQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
                    simp only [hO, hR, ↓reduceIte] at hRecvLe' ⊢; omega
                  · simp only [hR, ↓reduceIte] at hRecvLe' ⊢
                    by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                have hRemB' : min (min qOn' qTot') qRecv' ≤ rem' := by
                  dsimp only [qOn', qTot', qRecv', decAmt] at hRem' ⊢
                  by_cases hR : isKeyIndRecvQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
                    simp only [hO, hR, ↓reduceIte] at hRem' ⊢; omega
                  · simp only [hR, ↓reduceIte] at hRem' ⊢
                    by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                exact ih resp qOn' qTot' qSend' qRecv' st'
                  (if isKeyIndOnlineQuery (.inr kq) then onCnt + 1 else onCnt) rem'
                  hBO' hBT' hBS' hBR' hInv' hOnB' hSendB' hRecvB' hRemB')
              (by
                intro Δ ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL _
                  hStv hBuv hD1 hD2 hD3 hD4 hk
                have hLenS := hInv.spks_le_MSpk
                simp only [kemCcaInitPlug, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval, Env.get,
                  HExt.wk, hStv, hBuv, stSpks, stKeys, ActiveCoreState.toV, buPqspkB, bundleV,
                  ePbEq, pqOp, sePqPk, wkE_eval, pqAtomicOps, AtomicPureOp.eval]
                rw [List.take_of_length_le (by simpa using hLenS :
                  (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
                  list_find?_map]
                simp only [ActiveSpk.toV]
                cases hFindB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
                | none =>
                    simp only [Option.map_none, simulateQ_bind, StateT.run_bind,
                      bind_assoc]
                    rw [sim_sampBytes32 (C := kemCcaOracle) P decImplS]
                    simp only [StateT.run_lift, bind_assoc, pure_bind]
                    congr 1; funext coins
                    rw [sim_qPrim (C := kemCcaOracle) P decImplS]
                    simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get,
                      hBuv, bundleV, pure_bind]
                    cases hEnc : P.kemEncaps bu.pqspkB coins with
                    | none =>
                        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                        exact hk none remChal () (Nat.sub_le _ _) (by simp)
                    | some pair =>
                        rcases pair with ⟨ss, ct⟩
                        simp only [simulateQ_bind, StateT.run_bind,
                          simulateQ_pure, StateT.run_pure, pure_bind]
                        rw [sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS]
                        simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                          stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV,
                          pure_bind]
                        exact hk (some (ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache))
                          remChal () (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _)
                | some bHit =>
                    rcases bHit with ⟨bKey, bE⟩
                    have hSlotsLen : bE.revSlots.length ≤ activeMSend S b :=
                      hInv.slotsLen (bKey, bE) (List.mem_of_find?_eq_some hFindB)
                    simp only [Option.map_some, Expr.eval, Env.get,
                      seSlots, ActiveSpk.toV, stSendCnt, stCtrs, stCtrl, hStv, ActiveCoreState.toV,
                      pure_bind, ksSIdx]
                    rw [List.take_of_length_le (by simpa using hSlotsLen :
                      (bE.revSlots.map ActiveKemSlot.toV).length ≤ activeMSend S b),
                      list_find?_map]
                    have hFindSlEq : (bE.revSlots.find? fun x => decide (x.toV.1 = st.sendCnt)) =
                        (bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt) := rfl
                    rw [hFindSlEq]
                    cases hFindSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                    | none =>
                        simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
                        exact hk none remChal () (Nat.sub_le _ _) (by simp)
                    | some slot =>
                        simp only [Option.map_some, Expr.eval, Env.get,
                          ksCt, ActiveKemSlot.toV, simulateQ_bind, StateT.run_bind,
                          simulateQ_pure, StateT.run_pure, pure_bind]
                        let ρ4 : Env (PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ) :=
                          .cons slot.ct (.cons slot.toV (.cons bE.toV (.cons (bKey, bE.toV) ρ)))
                        have hFSB := eFirstSlotBelow_eval (activeMSend S b)
                          (seSlots (Expr.var (Var.succ (.succ .zero))))
                          (seBIdx (Expr.var (Var.succ (.succ .zero))))
                          (Expr.add (.add (.mulK (activeMSend S b) (stBStar (Expr.var (Var.succ (.succ (.succ (.succ stv)))))))
                            (stSStar (Expr.var (Var.succ (.succ (.succ (.succ stv))))))) (.nat 1))
                          (Expr.var .zero)
                          ρ4
                          bE.revSlots
                          (by simp [ρ4, seSlots, Expr.eval, Env.get, ActiveSpk.toV])
                          hSlotsLen
                        have hCutoff : (Expr.add (.add (.mulK (activeMSend S b)
                              (stBStar (Expr.var (Var.succ (.succ (.succ (.succ stv)))))))
                              (stSStar (Expr.var (Var.succ (.succ (.succ (.succ stv))))))) (.nat 1)).eval
                            ρ4 =
                            bStar * activeMSend S b + sStar + 1 := by
                          simp [ρ4, Expr.eval, stBStar, stSStar, stCtrl, Env.get, hStv,
                            ActiveCoreState.toV, Nat.mul_comm]
                        have hBIdxV : (seBIdx (Expr.var (Var.succ (.succ .zero)))).eval ρ4 = bE.bIdx := rfl
                        dsimp only [ρ4, seSlots, ActiveKemSlot.toV, ActiveSpk.toV] at hFSB hCutoff hBIdxV
                        rw [hFSB, hCutoff, hBIdxV]
                        simp only [ksSs0, ksRandSs, Expr.eval, Env.get]
                        cases hHit : activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx
                            (bStar * activeMSend S b + sStar + 1) slot.ct with
                        | none =>
                            have hBodyI : (simulateQ (chalFullImpl (SC := kemCcaSpec) P decImplS)
                                ((deriveRealHkdfC (C := kemCcaOracle)
                                    (Γ₀ := PB 32 :: PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ)
                                    (Γ := PB 32 :: PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ)
                                    (Var.succ (.succ (.succ (.succ (.succ d1v)))))
                                    (Var.succ (.succ (.succ (.succ (.succ d2v)))))
                                    (Var.succ (.succ (.succ (.succ (.succ d3v)))))
                                    Var.zero
                                    (Var.succ (.succ (.succ (.succ (.succ d4v)))))).eval
                                  (.cons (t := PB 32) slot.ss0 ρ4))).run () =
                                pure (drKeyV (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? slot.ss0)), ()) := by
                              refine Eq.trans (sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS _ _ _ _ _ _ ()) ?_
                              simp only [ρ4, HExt.wk, Env.get, hD1, hD2, hD3, hD4]
                            refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _) hBodyI)) ?_
                            simp only [pure_bind, Expr.eval, Env.get, hStv, stRemChal, stPrfCache,
                              stCtrs, stCtrl, ActiveCoreState.toV]
                            exact hk (some (slot.ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? slot.ss0), st.prfCache))
                              remChal () (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _)
                        | some hit =>
                            have hBodyI : (simulateQ (chalFullImpl (SC := kemCcaSpec) P decImplS)
                                ((deriveRealHkdfC (C := kemCcaOracle)
                                    (Γ₀ := PB 32 :: PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ)
                                    (Γ := PB 32 :: PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ)
                                    (Var.succ (.succ (.succ (.succ (.succ d1v)))))
                                    (Var.succ (.succ (.succ (.succ (.succ d2v)))))
                                    (Var.succ (.succ (.succ (.succ (.succ d3v)))))
                                    Var.zero
                                    (Var.succ (.succ (.succ (.succ (.succ d4v)))))).eval
                                  (.cons (t := PB 32) hit.randSs ρ4))).run () =
                                pure (drKeyV (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? hit.randSs)), ()) := by
                              refine Eq.trans (sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS _ _ _ _ _ _ ()) ?_
                              simp only [ρ4, HExt.wk, Env.get, hD1, hD2, hD3, hD4]
                            refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _) hBodyI)) ?_
                            simp only [pure_bind, Expr.eval, Env.get, hStv, stRemChal, stPrfCache,
                              stCtrs, stCtrl, ActiveCoreState.toV]
                            exact hk (some (slot.ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? hit.randSs), st.prfCache))
                              remChal () (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _))
              (by
                intro Δ ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL hRecvQ
                  hStv hBEv hHv hD1 hD2 hD3 hD4 hbSlots hk
                have hRPos : 0 < remChal := hRemPos hRecvQ
                simp only [kemCcaDecPlug, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval, Env.get,
                  HExt.wk]
                have hFSB := eFirstSlotBelow_eval (activeMSend S b)
                  (seSlots (Expr.var bEv)) (seBIdx (Expr.var bEv))
                  (Expr.add (.add (.mulK (activeMSend S b) (stBStar (Expr.var stv))) (stSStar (Expr.var stv))) (.nat 1))
                  (hdKemCt (Expr.var hv_)) ρ bE.revSlots
                  (by simp [seSlots, Expr.eval, hBEv, ActiveSpk.toV])
                  hbSlots
                have hCutoff : (Expr.add (.add (.mulK (activeMSend S b) (stBStar (Expr.var stv)))
                    (stSStar (Expr.var stv))) (.nat 1)).eval ρ = bStar * activeMSend S b + sStar + 1 := by
                  simp [Expr.eval, stBStar, stSStar, stCtrl, hStv, ActiveCoreState.toV,
                    Nat.mul_comm]
                have hBIdxV : (seBIdx (Expr.var bEv)).eval ρ = bE.bIdx := by
                  simp [seBIdx, Expr.eval, hBEv, ActiveSpk.toV]
                have hCtV : (hdKemCt (Expr.var hv_)).eval ρ = hdr.kemCt := by
                  simp [hdKemCt, Expr.eval, hHv, hdrV]
                rw [hFSB, hCutoff, hBIdxV, hCtV]
                cases hHit : activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx
                    (bStar * activeMSend S b + sStar + 1) hdr.kemCt with
                | some hit =>
                    simp only [Option.map_some, Expr.eval, Env.get, ksRandSs,
                      ActiveKemSlot.toV, simulateQ_bind, StateT.run_bind, simulateQ_pure,
                      StateT.run_pure, pure_bind]
                    rw [sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS]
                    simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                      stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
                    exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? hit.randSs)), st.prfCache)
                      remChal () (Nat.sub_le _ _) (by simp) (fun _ _ => Nat.le_succ _)
                | none =>
                    simp only [Option.map_none, Expr.eval, Env.get,
                      ActiveSpk.toV, stBStar, stRemChal, stCtrs, stCtrl, hStv,
                      ActiveCoreState.toV]
                    by_cases hBStar : bE.bIdx = bStar
                    · simp only [hBStar, decide_true, beq_self_eq_true, ↓reduceIte, hRPos,
                        simulateQ_bind, StateT.run_bind, pure_bind]
                      have hCt2 : (hdKemCt (Expr.var (Var.succ hv_))).eval (.cons (t := .nat) (remChal - 1) ρ) = hdr.kemCt := by
                        simpa [hdKemCt, Expr.eval, Env.get] using hCtV
                      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
                        (a₂ := pure (if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none
                                     else P.kemDecaps skStar hdr.kemCt, ())) (by
                          change (simulateQ (chalFullImpl (SC := kemCcaSpec) P decImplS)
                            (id <$> liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
                              (.inr (.decaps ((hdKemCt (Expr.var (Var.succ hv_))).eval (.cons (t := .nat) (remChal - 1) ρ))))))).run () = _
                          rw [hCt2]
                          simp only [id_map, simulateQ_query, OracleQuery.input_query,
                            OracleQuery.cont_query, chalFullImpl, QueryImpl.add_apply_inr,
                            decImplS, decImpl, StateT.run_lift]
                          split_ifs <;> simp))) ?_
                      refine Eq.trans (congrArg (· >>= _) (pure_bind _ _)) ?_
                      cases hDec : (if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none
                                    else P.kemDecaps skStar hdr.kemCt) with
                      | none =>
                          have hBodyN : (simulateQ (chalFullImpl (SC := kemCcaSpec) P decImplS)
                              (pure ((none : Option (Bytes × Bytes × Bytes)), remChal - 1,
                                (stPrfCache (Expr.var stv.succ.succ)).eval
                                  (.cons (t := .opt (PB 32)) none (.cons (t := .nat) (remChal - 1) ρ))))).run () =
                              pure (((none : Option (Bytes × Bytes × Bytes)), remChal - 1, st.prfCache.map activePrfEntryToV), ()) := by
                            simp only [Expr.eval, Env.get, hStv, stPrfCache, stCtrl,
                              ActiveCoreState.toV, simulateQ_pure, StateT.run_pure]
                          refine Eq.trans (congrArg (· >>= _) hBodyN) ?_
                          simp only [StateT.run_pure, pure_bind]
                          exact hk (none, st.prfCache) (remChal - 1) ()
                            (by simp [decAmt, hRecvQ]) (fun _ => le_rfl) (by simp)
                      | some ss =>
                          let decImplS' : QueryImpl kemCcaOracle.spec (StateT Unit ProbComp) := decImplS
                          have hBodyS : (simulateQ (chalFullImpl (SC := kemCcaOracle.spec) P decImplS')
                              (do
                                let x_1 ← (deriveRealHkdfC (C := kemCcaOracle)
                                    (Γ₀ := PB 32 :: .opt (PB 32) :: .nat :: Δ)
                                    (Γ := PB 32 :: .opt (PB 32) :: .nat :: Δ)
                                    (Var.succ (.succ (.succ d1v))) (Var.succ (.succ (.succ d2v)))
                                    (Var.succ (.succ (.succ d3v))) Var.zero
                                    (Var.succ (.succ (.succ d4v)))).eval
                                  (.cons (t := PB 32) ss (.cons (t := .opt (PB 32)) (some ss) (.cons (t := .nat) (remChal - 1) ρ)))
                                pure (some x_1, remChal - 1,
                                  (stPrfCache (Expr.var stv.succ.succ.succ.succ)).eval
                                    (.cons (t := drKeyT) x_1 (.cons (t := PB 32) ss (.cons (t := .opt (PB 32)) (some ss) (.cons (t := .nat) (remChal - 1) ρ))))))).run () =
                              pure ((some (drKeyV (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss))),
                                remChal - 1, st.prfCache.map activePrfEntryToV), ()) := by
                            simp only [simulateQ_bind, StateT.run_bind]
                            refine Eq.trans (congrArg (· >>= _)
                              (sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS' _ _ _ _ _ _ ())) ?_
                            simp only [Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                              stPrfCache, stCtrl, ActiveCoreState.toV, simulateQ_pure,
                              StateT.run_pure, pure_bind]
                          refine Eq.trans (congrArg (· >>= _) hBodyS) ?_
                          simp only [StateT.run_pure, pure_bind]
                          exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
                            (remChal - 1) () (by simp [decAmt, hRecvQ]) (by simp)
                            (fun _ _ => Nat.le_succ _)
                    · have hBF : (bE.bIdx == bStar) = false := beq_false_of_ne hBStar
                      simp only [hBStar, hBF, decide_false, Bool.false_eq_true, ↓reduceIte,
                        simulateQ_bind, StateT.run_bind]
                      rw [sim_qPrim (C := kemCcaOracle) P decImplS]
                      simp only [primImpl, PTag.enc, PTag.dec, sePqSk, hdKemCt, Expr.eval,
                        hBEv, hHv, ActiveSpk.toV, hdrV, pure_bind]
                      cases hDec : P.kemDecaps bE.pqSk hdr.kemCt with
                      | none =>
                          simp only [Expr.eval, Env.get, hStv,
                            stPrfCache, stCtrl, ActiveCoreState.toV, simulateQ_pure,
                            StateT.run_pure, pure_bind]
                          exact hk (none, st.prfCache) remChal () (Nat.sub_le _ _)
                            (fun _ => le_rfl) (by simp)
                      | some ss =>
                          simp only [simulateQ_bind, StateT.run_bind]
                          rw [sim_deriveRealHkdfC (C := kemCcaOracle) P decImplS]
                          simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                            stPrfCache, stCtrl, ActiveCoreState.toV, pure_bind]
                          exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
                            remChal () (Nat.sub_le _ _) (by simp) (fun _ _ => Nat.le_succ _))
            -- Match `hStep` to the goal
            rw [simulateQ_bind, StateT.run_bind]
            have hLeanStep : (leanImpl (.inr kq)).run st =
                activeKemChalStep P (activeMSend S b) roMode allowRevealDh
                  bStar sStar pkStar skStar ctStar ssStar kq st := rfl
            rw [hLeanStep]
            refine Eq.trans (congrArg _ (funext fun p => by cases p.2; rfl)) ?_
            refine Eq.trans hStep ?_
            simp only [activeKemChalStep, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
              pure_bind]
  -- Outer `evalDist` assembly
  unfold kemIndCcaExp dslKemCcaAdv CostedReduction.eval activeKemChalRun
  dsimp only
  refine EvalDistEq.bind_right ($ᵗ Bool) fun bBit => ?_
  have hStepInner : ∀ (pkStar skStar : Bytes) (rStar : Bytes),
      (match P.kemEncaps pkStar rStar with
       | some (ss0, ctStar) => do
           let ss1 ← sampleBytes32
           let ssStar := if bBit then ss0 else ss1
           let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
             if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
           let b' ← simulateQ (primBaseImpl P + decImpl)
             (do
               let (aIn, st0) ← (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).init.eval
                 (.cons (pkStar, ctStar, ssStar) .nil)
               let (b', st') ← (simulateQ (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).impl A.1.run).run st0
               (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).finish.eval (.cons st' (.cons b' .nil)))
           return (b' == bBit)
       | none => $ᵗ Bool) =ᵈ
      (do
        let k ← sampleFin (activeMSpk S b * activeMSend S b)
        match P.kemEncaps pkStar rStar with
        | none => do let z ← $ᵗ Bool; pure (z == bBit)
        | some (ss0, ctStar) => do
            let ss1 ← sampleBytes32
            let ssStar := if bBit then ss0 else ss1
            let secb ← $ᵗ Bool
            let (b', finalSt) ←
              (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh
                (k.val / activeMSend S b) (k.val % activeMSend S b) pkStar skStar ctStar ssStar)
                A.1.run).run (ActiveCoreState.empty S secb)
            let z ← (if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
            pure (z == bBit)) := by
    intro pkStar skStar rStar
    cases hEnc : P.kemEncaps pkStar rStar with
    | none =>
        have h1 : ($ᵗ Bool : ProbComp Bool) =ᵈ ((fun z => z == bBit) <$> ($ᵗ Bool : ProbComp Bool)) :=
          (evalDistEq_uniformBool_beq bBit).symm
        have h2 : ((fun z => z == bBit) <$> ($ᵗ Bool : ProbComp Bool)) =ᵈ
            (do let k ← sampleFin (activeMSpk S b * activeMSend S b); let z ← $ᵗ Bool; pure (z == bBit)) :=
          (evalDistEq_bind_const (sampleFin (activeMSpk S b * activeMSend S b))
            (do let z ← $ᵗ Bool; pure (z == bBit))).symm
        simpa [map_eq_bind_pure_comp, bind_pure] using h1.trans h2
    | some pair =>
        rcases pair with ⟨ss0, ctStar⟩
        have hMaxSpk : max (activeMSpk S b) 1 = activeMSpk S b := Nat.max_eq_left hSpkPos
        have hMaxSend : max (activeMSend S b) 1 = activeMSend S b := Nat.max_eq_left hSendPos
        have hInnerSs1 : ∀ ss1 : Bytes,
            let ssStar := if bBit then ss0 else ss1
            let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
              if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
            (do
              let b' ← simulateQ (primBaseImpl P + decImpl)
                (do
                  let (aIn, st0) ← (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).init.eval
                    (.cons (pkStar, ctStar, ssStar) .nil)
                  let (b', st') ← (simulateQ (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).impl A.1.run).run st0
                  (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).finish.eval (.cons st' (.cons b' .nil)))
              return (b' == bBit)) =ᵈ
            (do
              let k ← sampleFin (activeMSpk S b * activeMSend S b)
              let secb ← $ᵗ Bool
              let (b', finalSt) ←
                (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh
                  (k.val / activeMSend S b) (k.val % activeMSend S b) pkStar skStar ctStar ssStar)
                  A.1.run).run (ActiveCoreState.empty S secb)
              let z ← (if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
              pure (z == bBit)) := by
          intro ss1
          dsimp only
          let ssStar := if bBit then ss0 else ss1
          let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
            if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
          let decImplS : QueryImpl kemCcaSpec (StateT Unit ProbComp) := fun q => StateT.lift (decImpl q)
          let fBody : Nat → Nat → Bool → ProbComp Bool := fun bStar sStar secb =>
            (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
              pkStar skStar ctStar ssStar) A.1.run).run (ActiveCoreState.empty S secb) >>=
            fun p => (if activeAllTestedClean hybridCheck p.2 then pure (p.1 == secb) else $ᵗ Bool) >>=
            fun z => pure (z == bBit)
          have hUnfold :
              (do
                let b' ← simulateQ (primBaseImpl P + decImpl)
                  (do
                    let (aIn, st0) ← (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).init.eval
                      (.cons (pkStar, ctStar, ssStar) .nil)
                    let (b', st') ← (simulateQ (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).impl A.1.run).run st0
                    (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).finish.eval (.cons st' (.cons b' .nil)))
                return (b' == bBit)) =
              (do
                let secb ← $ᵗ Bool
                let bStar ← sampleIndex (activeMSpk S b)
                let sStar ← sampleIndex (activeMSend S b)
                fBody bStar sStar secb) := by
            rw [simulateQ_sum_eq_stateT_unit P decImpl]
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            rw [simulateQ_bind, StateT.run_bind]
            have hInit :
                (simulateQ (chalFullImpl P decImplS)
                  ((hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).init.eval
                    (.cons (pkStar, ctStar, ssStar) .nil))).run () =
                (do
                  let secb ← $ᵗ Bool
                  let bStar ← sampleIndex (activeMSpk S b)
                  let sStar ← sampleIndex (activeMSend S b)
                  pure (((), (ActiveCoreState.empty S secb).toV bStar sStar
                    (pkStar, ctStar, ssStar) 0 (hndlKemDecQueryBudget S b)), ())) := by
              simp only [hndlKemCcaActiveRed, hndlKemCcaInitC, bindV, Comp.eval, simulateQ_bind,
                StateT.run_bind]
              refine Eq.trans (congrArg (· >>= _) (sim_sampBool_kem P decImplS _ ())) ?_
              simp only [bind_assoc, pure_bind]
              refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
              refine Eq.trans (congrArg (· >>= _) (sim_sampIndex_kem P decImplS _ _ ())) ?_
              rw [hMaxSpk]; simp only [bind_assoc, pure_bind]
              refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
              refine Eq.trans (congrArg (· >>= _) (sim_sampIndex_kem P decImplS _ _ ())) ?_
              rw [hMaxSend]; simp only [bind_assoc, pure_bind]
              refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
              simp [mkState, hv, Expr.eval, Env.get, HExt.wk, ActiveCoreState.empty,
                ActiveCoreState.toV, simulateQ_pure, StateT.run_pure]
            rw [hInit]
            simp only [bind_assoc, pure_bind]
            refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
            refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
            refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
            have hRun := hSim pkStar skStar ctStar ssStar bStar sStar A.1.run
              b.q_on b.q_total S.N_send_tot S.N_recv_tot (ActiveCoreState.empty S secb) 0
              (hndlKemDecQueryBudget S b)
              A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1
              (CoreCapInv.empty S b secb)
              (by simp [activeMOn])
              (by simp [ActiveCoreState.empty, activeMSend, activeMOn])
              (by simp [ActiveCoreState.empty, activeMRecv, activeMOn])
              (by simp [hndlKemDecQueryBudget])
            have hSecb : ∀ (st : ActiveCoreState S),
                ((simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
                  pkStar skStar ctStar ssStar) A.1.run).run st >>=
                fun p => (if activeAllTestedClean hybridCheck p.2 then pure (p.1 == p.2.secb) else $ᵗ Bool) >>=
                  fun out => pure (out == bBit)) =
                ((simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
                  pkStar skStar ctStar ssStar) A.1.run).run st >>=
                fun p => (if activeAllTestedClean hybridCheck p.2 then pure (p.1 == st.secb) else $ᵗ Bool) >>=
                  fun out => pure (out == bBit)) := by
              have hPres : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S)
                  (p : Bool × ActiveCoreState S),
                  p ∈ support ((simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
                    pkStar skStar ctStar ssStar) oa).run st) → p.2.secb = st.secb := by
                intro oa
                induction oa using OracleComp.inductionOn with
                | pure a => intro st p hp; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                | query_bind q k ih =>
                    intro st p hp
                    rw [simulateQ_bind, simulateQ_query] at hp
                    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
                      StateT.run_bind, mem_support_bind_iff] at hp
                    rcases hp with ⟨⟨r, st₁⟩, h1, h2⟩
                    have hStepSec : st₁.secb = st.secb := by
                      cases q with
                      | inl u =>
                          change (r, st₁) ∈ support ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
                            fun v => pure (v, st)) at h1
                          simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
                          rcases h1 with ⟨_, _, hEq⟩; cases hEq; rfl
                      | inr kq =>
                          dsimp only [activeKemChalImpl, QueryImpl.add_apply_inr, activeKemChalStep,
                            StateT.run, StateT.mk] at h1
                          rw [map_eq_bind_pure_comp] at h1
                          simp only [mem_support_bind_iff, mem_support_pure_iff, Function.comp_def] at h1
                          rcases h1 with ⟨⟨⟨_, st'⟩, _⟩, hD, hEq⟩; cases hEq
                          exact activeDispatch_preserves_secb hD
                    exact (ih r st₁ p h2).trans hStepSec
              intro st
              refine bind_congr_of_forall_mem_support _ fun p hp => ?_
              rw [hPres A.1.run st p hp]
            have hEq1 := congrArg (fun m => m >>= fun p => pure (p.1 == bBit)) hRun
            simp only [bind_assoc, pure_bind] at hEq1
            exact Eq.trans hEq1 (hSecb (ActiveCoreState.empty S secb))
          rw [hUnfold]
          have hSw1 := evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool)
            (sampleIndex (activeMSpk S b)) fun secb bStar =>
              sampleIndex (activeMSend S b) >>= fun sStar => fBody bStar sStar secb
          have hSw2 := EvalDistEq.bind_right (sampleIndex (activeMSpk S b)) fun bStar =>
            evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool)
              (sampleIndex (activeMSend S b)) (fun secb sStar => fBody bStar sStar secb)
          have hProd := evalDistEq_sampleIndex_prod hSpkPos hSendPos
            (fun bStar sStar => ($ᵗ Bool : ProbComp Bool) >>= fun secb => fBody bStar sStar secb)
          exact (hSw1.trans hSw2).trans hProd
        exact (EvalDistEq.bind_right sampleBytes32 hInnerSs1).trans
          (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin (activeMSpk S b * activeMSend S b)) _)
  refine (EvalDistEq.bind_right (sampleKemKeyGen P) fun kp =>
    (EvalDistEq.bind_right sampleCoins32 fun rStar => by
      have h := hStepInner kp.1 kp.2 rStar
      cases hE : P.kemEncaps kp.1 rStar with
      | none => simp only [hE] at h ⊢; exact h
      | some p => simp only [hE] at h ⊢; exact h).trans
      (evalDistEq_bind_bind_swap sampleCoins32 (sampleFin (activeMSpk S b * activeMSend S b))
        (fun rStar k =>
          match P.kemEncaps kp.1 rStar with
          | none => do let z ← $ᵗ Bool; pure (z == bBit)
          | some (ss0, ctStar) => do
              let ss1 ← sampleBytes32
              let ssStar := if bBit then ss0 else ss1
              let secb ← $ᵗ Bool
              let (b', finalSt) ←
                (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh
                  (k.val / activeMSend S b) (k.val % activeMSend S b) kp.1 kp.2 ctStar ssStar)
                  A.1.run).run (ActiveCoreState.empty S secb)
              let z ← (if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
              pure (z == bBit)))).trans ?_
  refine (evalDistEq_bind_bind_swap (sampleKemKeyGen P)
    (sampleFin (activeMSpk S b * activeMSend S b)) _).trans ?_
  refine EvalDistEq.bind_right (sampleFin (activeMSpk S b * activeMSend S b)) fun k => ?_
  simp only [bind_assoc]
  refine EvalDistEq.bind_right (sampleKemKeyGen P) fun kp => ?_
  refine EvalDistEq.bind_right sampleCoins32 fun rStar => ?_
  cases P.kemEncaps kp.1 rStar with
  | none => rfl
  | some p => simp only [bind_assoc]; rfl

/-- Exact stateful simulation of `evalSlotKdfPrfC` against the challenger-side `hkdfPrf` oracle. -/
private theorem sim_evalSlotKdfPrfC {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (bBit : Bool) (ssChal : Bytes)
    {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT S)) (bIdxv sMinv : Var Δ .nat)
    (randSsv d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal : Nat) (bIdx sMin : Nat) (randSs d1 d2 d3 : Bytes) (d4? : Option Bytes)
    (cCache : List (HkdfPrfQuery × DRKey))
    (hStv : ρ.get stv = st.toV bStar sStar chalIn onCnt remChal)
    (hBIdx : ρ.get bIdxv = bIdx) (hSMin : ρ.get sMinv = sMin)
    (hRandSs : ρ.get randSsv = randSs)
    (hD1 : ρ.get d1v = d1) (hD2 : ρ.get d2v = d2) (hD3 : ρ.get d3v = d3) (hD4 : ρ.get d4v = d4?)
    (hPrfLen : st.prfCache.length ≤ activeMSess S b)
    (hRemPos : 0 < remChal)
    (kD : (drKeyT.denote × Nat × List prfCacheEntryT.denote) → List (HkdfPrfQuery × DRKey) → ProbComp α)
    (kL : (DRKey × List ActivePrfEntry) → List (HkdfPrfQuery × DRKey) → ProbComp α)
    (hk : ∀ dk cache' rem' cCache', remChal - 1 ≤ rem' → cache'.length ≤ st.prfCache.length + 1 →
      kD (drKeyV dk, (rem', cache'.map activePrfEntryToV)) cCache' = kL (dk, cache') cCache') :
    let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
      fun q => do
        if bBit then return P.hkdfDerive96 (q.buildIkm ssChal)
        else
          let cache ← get
          match cache.find? fun (q', _) => q' == q with
          | some (_, dk) => return dk
          | none =>
              let dk ← liftM sampleDRKey96
              set ((q, dk) :: cache)
              return dk
    let evalSlotLean : StateT (List (HkdfPrfQuery × DRKey)) ProbComp (DRKey × List ActivePrfEntry) := do
      let pairIdx := bIdx * activeMSend S b + sMin
      let kStar := bStar * activeMSend S b + sStar
      if pairIdx < kStar then
        match activeFindPrfCache st.prfCache bIdx sMin (d1, d2, d3, d4?) with
        | some dk => return (dk, st.prfCache)
        | none =>
            let dk ← StateT.lift sampleDRKey96
            return (dk, ((bIdx, sMin), ((d1, d2, d3, d4?), dk)) :: st.prfCache)
      else if pairIdx == kStar then
        let qPrf := dhTupleToPrfQuery (d1, d2, d3, d4?)
        if bBit then
          return (P.hkdfDerive96 (qPrf.buildIkm ssChal), st.prfCache)
        else
          let cache ← get
          match cache.find? fun (q', _) => q' == qPrf with
          | some (_, dk) => return (dk, st.prfCache)
          | none =>
              let dk ← StateT.lift sampleDRKey96
              set ((qPrf, dk) :: cache)
              return (dk, st.prfCache)
      else
        return (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? randSs), st.prfCache)
    ((simulateQ (chalFullImpl P prfImpl)
      ((evalSlotKdfPrfC S b stv bIdxv sMinv randSsv d1v d2v d3v d4v).eval ρ)).run cCache >>=
      fun p => kD p.1 p.2) =
    (evalSlotLean.run cCache >>= fun p => kL p.1 p.2) := by
  intro prfImpl evalSlotLean
  simp only [evalSlotKdfPrfC, evalSlotLean, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval,
    Env.get, HExt.wk, hStv, hBIdx, hSMin, stBStar, stSStar, stRemChal, stPrfCache, stCtrs, stCtrl,
    ActiveCoreState.toV, Nat.mul_comm]
  by_cases hLt : bIdx * activeMSend S b + sMin < bStar * activeMSend S b + sStar
  · simp only [hLt, decide_true, ↓reduceIte]
    rw [eFindPrfCache_eval (activeMSess S b) _ _ _ _ _ _ _ ρ st.prfCache
      (by simp [Expr.eval, hStv, ActiveCoreState.toV])
      hPrfLen]
    simp only [Expr.eval, hBIdx, hSMin, hD1, hD2, hD3, hD4]
    cases hHit : activeFindPrfCache st.prfCache bIdx sMin (d1, d2, d3, d4?) with
    | some dk =>
        simp only [Option.map_some, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hk dk st.prfCache remChal cCache (Nat.sub_le _ _) (Nat.le_succ _)
    | none =>
        simp only [Option.map_none]
        rw [simulateQ_bind, StateT.run_bind]
        refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _) (sim_sampDRKey96_prf P prfImpl ρ cCache))) ?_
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
        refine congrArg (sampleDRKey96 >>= ·) (funext fun dk => ?_)
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hk dk (((bIdx, sMin), ((d1, d2, d3, d4?), dk)) :: st.prfCache) remChal cCache
          (Nat.sub_le _ _) (by simp)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : bIdx * activeMSend S b + sMin = bStar * activeMSend S b + sStar
    · simp only [hEq, decide_true, beq_self_eq_true, ↓reduceIte, hRemPos,
        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
        (a₂ := (prfImpl (dhTupleToPrfQuery (d1, d2, d3, d4?))).run cCache >>=
          fun (dk, cCache') => pure (drKeyV dk, cCache')) (by
        rw [hD4]
        cases hD4Val : d4? with
        | none =>
            dsimp only [hkdfPrfOracle, pqHkdfPrfIface, pqAuthChalIface, pqOp, Expr.eval, Env.get,
              pqAtomicOps, AtomicPureOp.eval]
            simp only [map_eq_bind_pure_comp, Function.comp_def]
            change ((prfImpl (dhTupleToPrfQuery (ρ.get d1v, ρ.get d2v, ρ.get d3v, none))).run cCache >>=
              fun p => pure (drKeyV p.1, p.2)) = _
            rw [hD1, hD2, hD3]
        | some d4 =>
            dsimp only [hkdfPrfOracle, pqHkdfPrfIface, pqAuthChalIface, pqOp, Expr.eval, Env.get,
              pqAtomicOps, AtomicPureOp.eval]
            simp only [map_eq_bind_pure_comp, Function.comp_def]
            change ((prfImpl (dhTupleToPrfQuery (ρ.get d1v, ρ.get d2v, ρ.get d3v, some d4))).run cCache >>=
              fun p => pure (drKeyV p.1, p.2)) = _
            rw [hD1, hD2, hD3]))) ?_
      cases bBit with
      | true =>
          simp only [prfImpl, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk (P.hkdfDerive96 ((dhTupleToPrfQuery (d1, d2, d3, d4?)).buildIkm ssChal))
            st.prfCache (remChal - 1) cCache le_rfl (Nat.le_succ _)
      | false =>
          simp only [prfImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
            pure_bind]
          cases cCache.find? fun (q', _) => q' == dhTupleToPrfQuery (d1, d2, d3, d4?) with
          | some hit =>
              simp only [StateT.run_pure, pure_bind]
              exact hk hit.2 st.prfCache (remChal - 1) cCache le_rfl (Nat.le_succ _)
          | none =>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                StateT.run_pure, bind_assoc, pure_bind]
              change (sampleDRKey96 >>= fun dk =>
                kD (drKeyV dk, remChal - 1, List.map activePrfEntryToV st.prfCache)
                  ((dhTupleToPrfQuery (d1, d2, d3, d4?), dk) :: cCache)) =
                (sampleDRKey96 >>= fun dk =>
                  kL (dk, st.prfCache) ((dhTupleToPrfQuery (d1, d2, d3, d4?), dk) :: cCache))
              refine congrArg (sampleDRKey96 >>= ·) (funext fun dk => ?_)
              exact hk dk st.prfCache (remChal - 1) ((dhTupleToPrfQuery (d1, d2, d3, d4?), dk) :: cCache)
                le_rfl (Nat.le_succ _)
    · have hEqF : (bIdx * activeMSend S b + sMin == bStar * activeMSend S b + sStar) = false :=
        beq_false_of_ne hEq
      simp only [hEq, hEqF, decide_false, Bool.false_eq_true, ↓reduceIte,
        simulateQ_bind, StateT.run_bind]
      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
        (sim_deriveRealHkdfC_prf P prfImpl d1v d2v d3v randSsv d4v ρ cCache))) ?_
      simp only [HExt.wk, hD1, hD2, hD3, hD4, hRandSs, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hk (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? randSs)) st.prfCache remChal cCache
        (Nat.sub_le _ _) (Nat.le_succ _)

set_option maxHeartbeats 800000 in
/-- **Exact `evalDist` bridge for `dslHkdfPrfAdv` (`hndlHkdfPrfActiveRed`):**
for any `0 < activeMSpk S b`, `0 < activeMSend S b`, and `A : BoundedAdv (KeyIndAdversary S) b`,
`hkdfPrfExp P (dslHkdfPrfAdv ... A.1)` has the exact same distribution as uniformly sampling
`(bBit, k)` and running `activePrfChalRun`. -/
theorem evalDist_hkdfPrfExp_dslHkdfPrfAdv {S : Setup} {P : Primitives} {b : QueryBudget}
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    letI : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
    hkdfPrfExp P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) =ᵈ
      (do
        let bBit ← $ᵗ Bool
        let k ← sampleFin (activeMSpk S b * activeMSend S b)
        let z ← activePrfChalRun S P b roMode allowRevealDh hybridCheck A.1
          (k.val / activeMSend S b) (k.val % activeMSend S b) bBit
        pure (z == bBit)) := by
  let : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  have hSim : ∀ (bBit : Bool) (ssChal : Bytes) (bStar sStar : Nat),
      let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
        fun q => do
          if bBit then return P.hkdfDerive96 (q.buildIkm ssChal)
          else
            let cache ← get
            match cache.find? fun (q', _) => q' == q with
            | some (_, dk) => return dk
            | none =>
                let dk ← liftM sampleDRKey96
                set ((q, dk) :: cache)
                return dk
      let dslImpl := handlerImpl (C := pqKeyIndCodec S) (hndlHkdfPrfHandleC S b roMode allowRevealDh)
      let finEval : (hndlStateT S).denote → Bool → OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool :=
        fun stV' b' => (hndlFinishC (C := hkdfPrfOracle) S b hybridCheck).eval (.cons stV' (.cons b' .nil))
      let leanImpl := activePrfChalImpl (S := S) P (activeMSend S b) roMode allowRevealDh
        bStar sStar bBit ssChal
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot qSend qRecv : Nat)
        (st : ActiveCoreState S) (onCnt remChal : Nat)
        (cCache : List (HkdfPrfQuery × DRKey)),
        oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
        oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
        oa.IsQueryBoundP isKeyIndSendQuery qSend →
        oa.IsQueryBoundP isKeyIndRecvQuery qRecv →
        CoreCapInv S b st onCnt →
        onCnt + min qOn qTot ≤ activeMOn S b →
        st.sendCnt + min (min qOn qTot) qSend ≤ activeMSend S b →
        st.recvCnt + min (min qOn qTot) qRecv ≤ activeMRecv S b →
        min (min qOn qTot) (qSend + qRecv) ≤ remChal →
        (simulateQ (chalFullImpl P prfImpl)
          (do
            let (b', stV') ← (simulateQ dslImpl oa).run
              (st.toV bStar sStar ([], [], []) onCnt remChal)
            finEval stV' b')).run cCache =
        ((simulateQ leanImpl oa).run (st, cCache) >>= fun (b', finalSt, finalCC) =>
          (if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) >>=
            fun out => pure (out, finalCC)) := by
    intro bBit ssChal bStar sStar prfImpl dslImpl finEval leanImpl oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro qOn qTot qSend qRecv st onCnt remChal cCache _ _ _ _ hInv _ _ _ _
        rw [simulateQ_pure (impl := dslImpl), simulateQ_pure (impl := leanImpl),
          StateT.run_pure (m := OracleComp (PrimBaseSpec + hkdfPrfSpec)),
          StateT.run_pure (m := ProbComp), pure_bind, pure_bind]
        dsimp only [finEval, hndlFinishC, Comp.eval]
        rw [eAllTestedClean_eval hybridCheck (.var .zero)
          (.cons (st.toV bStar sStar ([], [], []) onCnt remChal) (.cons (t := .bool) a .nil))
          st bStar sStar ([], [], []) onCnt remChal rfl
          hInv.prins_le_MId hInv.spks_le_MSpk (hInv.sendEq ▸ hInv.sendLe)
          (hInv.recvEq ▸ hInv.recvLe)]
        cases activeAllTestedClean hybridCheck st with
        | false =>
            change (simulateQ (chalFullImpl P prfImpl)
              ((sampBool (C := hkdfPrfOracle)).eval (.cons (st.toV bStar sStar ([], [], []) onCnt remChal)
                (.cons (t := .bool) a .nil)))).run cCache = _
            simpa only [Bool.false_eq_true, ↓reduceIte] using sim_sampBool_prf P prfImpl _ cCache
        | true =>
            change (simulateQ (chalFullImpl P prfImpl)
              (pure ((eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))).eval
                (.cons (st.toV bStar sStar ([], [], []) onCnt remChal)
                  (.cons (t := .bool) a .nil))))).run cCache = _
            rw [eBoolEq_eval]
            simp only [Expr.eval, Env.get, stSecb, stCtrl, ActiveCoreState.toV,
              simulateQ_pure, StateT.run_pure, ↓reduceIte, pure_bind]
    | query_bind q k ih =>
        intro qOn qTot qSend qRecv st onCnt remChal cCache hBOn hBTot hBSend hBRecv hInv
          hOnB hSendB hRecvB hRemB
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend hBRecv
        cases q with
        | inl u =>
            rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
              simulateQ_bind (impl := leanImpl), simulateQ_query (impl := leanImpl)]
            dsimp only [OracleQuery.input_query, OracleQuery.cont_query, dslImpl, handlerImpl,
              activePrfChalImpl, QueryImpl.add_apply_inl]
            rw [id_map, id_map, StateT.run_bind, StateT.run_bind]
            change ((simulateQ (chalFullImpl P prfImpl)
              (((liftM (OracleSpec.query (spec := PrimBaseSpec + hkdfPrfSpec) (.inl (.inl u))) :
                  OracleComp (PrimBaseSpec + hkdfPrfSpec) _) >>=
                fun v => (simulateQ dslImpl (k v)).run
                  (st.toV bStar sStar ([], [], []) onCnt remChal)) >>= fun p =>
                finEval p.2 p.1)).run cCache) =
              ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
                (simulateQ leanImpl (k v)).run (st, cCache) >>= fun x =>
                  (if activeAllTestedClean hybridCheck x.2.1 then pure (x.1 == x.2.1.secb) else $ᵗ Bool) >>=
                    fun out => pure (out, x.2.2))
            rw [bind_assoc, simulateQ_bind, StateT.run_bind]
            have hF : (simulateQ (chalFullImpl P prfImpl)
                (liftM (OracleSpec.query (spec := PrimBaseSpec + hkdfPrfSpec) (.inl (.inl u))))).run cCache =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, cCache)) := rfl
            rw [hF, bind_assoc]
            congr 1; funext v
            rw [pure_bind]
            have hOn' := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at hOn'
            have hTot' := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hTot'
            have hSend' := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at hSend'
            have hRecv' := hBRecv.2 v; simp only [isKeyIndRecvQuery, ↓reduceIte] at hRecv'
            exact ih v qOn qTot qSend qRecv st onCnt remChal cCache hOn' hTot' hSend' hRecv'
              hInv hOnB hSendB hRecvB hRemB
        | inr kq =>
            have hTotPos : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hOnLt : isKeyIndOnlineQuery (.inr kq) → onCnt < activeMOn S b := fun hO => by
              have hPos : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              omega
            have hSendLt : isKeyIndSendQuery (.inr kq) → st.sendCnt < activeMSend S b := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              omega
            have hRecvLt : isKeyIndRecvQuery (.inr kq) → st.recvCnt < activeMRecv S b := fun hR => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
              omega
            have hRemPosS : isKeyIndSendQuery (.inr kq) → 0 < remChal := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              omega
            have hRemPosR : isKeyIndRecvQuery (.inr kq) → 0 < remChal := fun hR => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
              omega
            let decAmt := if isKeyIndSendQuery (.inr kq) ∨ isKeyIndRecvQuery (.inr kq) then 1 else 0
            rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
              simulateQ_bind (impl := leanImpl), simulateQ_query (impl := leanImpl)]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              dslImpl, hndlHkdfPrfHandleC, StateT.run_bind, bind_assoc]
            have hStep := sim_active_dispatch_step (C := hkdfPrfOracle)
              (σ := List (HkdfPrfQuery × DRKey))
              S P b roMode allowRevealDh false prfImpl
              (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b)
              (fun _ => do
                let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
                let slots ← StateT.lift (genNormalSlotsLean P (activeMSend S b) pqPk)
                return (pqPk, pqSk, slots))
              (fun st' bu dh1 dh2 dh3 dh4? => do
                match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
                | none =>
                    let coins ← StateT.lift sampleBytes32
                    match P.kemEncaps bu.pqspkB coins with
                    | none => return none
                    | some (ss, ct) =>
                        return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
                | some (_, bE) =>
                    match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
                    | none => return none
                    | some slot =>
                        match activeFirstSlot bE.revSlots slot.ct with
                        | none => return none
                        | some slotMin =>
                            let pairIdx := bE.bIdx * activeMSend S b + slotMin.sIdx
                            let kStar := bStar * activeMSend S b + sStar
                            let (dk, cache') ←
                              (if pairIdx < kStar then
                                match activeFindPrfCache st'.prfCache bE.bIdx slotMin.sIdx (dh1, dh2, dh3, dh4?) with
                                | some dk => pure (dk, st'.prfCache)
                                | none => do
                                    let dk ← StateT.lift sampleDRKey96
                                    pure (dk, ((bE.bIdx, slotMin.sIdx), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
                              else if pairIdx == kStar then
                                let qPrf := dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)
                                if bBit then
                                  pure (P.hkdfDerive96 (qPrf.buildIkm ssChal), st'.prfCache)
                                else do
                                  let cache ← get
                                  match cache.find? fun (q', _) => q' == qPrf with
                                  | some (_, dk) => pure (dk, st'.prfCache)
                                  | none => do
                                      let dk ← StateT.lift sampleDRKey96
                                      set ((qPrf, dk) :: cache)
                                      pure (dk, st'.prfCache)
                              else
                                pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? slotMin.randSs), st'.prfCache))
                            return some (slot.ct, dk, cache'))
              (fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
                match activeFirstSlot bEntry.revSlots hdr.kemCt with
                | none =>
                    match P.kemDecaps bEntry.pqSk hdr.kemCt with
                    | none => return (none, st'.prfCache)
                    | some ss =>
                        return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
                | some slotMin =>
                    let pairIdx := bEntry.bIdx * activeMSend S b + slotMin.sIdx
                    let kStar := bStar * activeMSend S b + sStar
                    let (dk, cache') ←
                      (if pairIdx < kStar then
                        match activeFindPrfCache st'.prfCache bEntry.bIdx slotMin.sIdx (dh1, dh2, dh3, dh4?) with
                        | some dk => pure (dk, st'.prfCache)
                        | none => do
                            let dk ← StateT.lift sampleDRKey96
                            pure (dk, ((bEntry.bIdx, slotMin.sIdx), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
                      else if pairIdx == kStar then
                        let qPrf := dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)
                        if bBit then
                          pure (P.hkdfDerive96 (qPrf.buildIkm ssChal), st'.prfCache)
                        else do
                          let cache ← get
                          match cache.find? fun (q', _) => q' == qPrf with
                          | some (_, dk) => pure (dk, st'.prfCache)
                          | none => do
                              let dk ← StateT.lift sampleDRKey96
                              set ((qPrf, dk) :: cache)
                              pure (dk, st'.prfCache)
                      else
                        pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? slotMin.randSs), st'.prfCache))
                    return (some dk, cache'))
              st bStar sStar ([], [], []) onCnt remChal decAmt kq cCache
              hInv hOnLt hSendLt hRecvLt
              (by simp [StateT.run_bind, StateT.run_lift])
              (by
                intro p hp
                simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨⟨kp, _⟩, _, ⟨slots, _⟩, hS, rfl⟩
                exact genNormalSlotsLean_length_le
                  (And.left (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS)))
              (fun resp stV' cc' =>
                (simulateQ (chalFullImpl P prfImpl)
                  (do
                    let (b', stV'') ← (simulateQ dslImpl (k resp)).run stV'
                    finEval stV'' b')).run cc')
              (fun resp st' cc' =>
                ((simulateQ leanImpl (k resp)).run (st', cc') >>= fun (b', finalSt, finalCC) =>
                  (if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) >>=
                    fun out => pure (out, finalCC)))
              (fun resp st' rem' cc' hInv' hSendLe' hRecvLe' hRem' => by
                let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
                let qTot' := qTot - 1
                let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
                let qRecv' := if isKeyIndRecvQuery (.inr kq) then qRecv - 1 else qRecv
                have hBO' : (k resp).IsQueryBoundP isKeyIndOnlineQuery qOn' := hBOn.2 resp
                have hBT' : (k resp).IsQueryBoundP (fun q => isGameQuery q = true) qTot' := hBTot.2 resp
                have hBS' : (k resp).IsQueryBoundP isKeyIndSendQuery qSend' := hBSend.2 resp
                have hBR' : (k resp).IsQueryBoundP isKeyIndRecvQuery qRecv' := hBRecv.2 resp
                have hOnB' : (if isKeyIndOnlineQuery (.inr kq) then onCnt + 1 else onCnt) + min qOn' qTot' ≤ activeMOn S b := by
                  dsimp only [qOn', qTot']
                  by_cases hO : isKeyIndOnlineQuery (.inr kq)
                  · have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    simp only [hO, ↓reduceIte]; omega
                  · simp only [hO, ↓reduceIte]; omega
                have hSendB' : st'.sendCnt + min (min qOn' qTot') qSend' ≤ activeMSend S b := by
                  dsimp only [qOn', qTot', qSend']
                  by_cases hS : isKeyIndSendQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
                    simp only [hO, hS, ↓reduceIte] at hSendLe' ⊢; omega
                  · simp only [hS, ↓reduceIte] at hSendLe' ⊢
                    by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                have hRecvB' : st'.recvCnt + min (min qOn' qTot') qRecv' ≤ activeMRecv S b := by
                  dsimp only [qOn', qTot', qRecv']
                  by_cases hR : isKeyIndRecvQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
                    simp only [hO, hR, ↓reduceIte] at hRecvLe' ⊢; omega
                  · simp only [hR, ↓reduceIte] at hRecvLe' ⊢
                    by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                have hRemB' : min (min qOn' qTot') (qSend' + qRecv') ≤ rem' := by
                  dsimp only [qOn', qTot', qSend', qRecv', decAmt] at hRem' ⊢
                  by_cases hS : isKeyIndSendQuery (.inr kq)
                  · have hO : isKeyIndOnlineQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
                    have hNR : ¬ isKeyIndRecvQuery (.inr kq) := by
                      cases kq <;> simp [isKeyIndSendQuery, isKeyIndRecvQuery] at hS ⊢
                    have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                    have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
                    simp only [hO, hS, hNR, true_or, ↓reduceIte] at hRem' ⊢; omega
                  · by_cases hR : isKeyIndRecvQuery (.inr kq)
                    · have hO : isKeyIndOnlineQuery (.inr kq) := by
                        cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at hR ⊢
                      have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
                      have hP2 : 0 < qRecv := hBRecv.1.resolve_left (not_not.mpr hR)
                      simp only [hO, hS, hR, or_true, ↓reduceIte] at hRem' ⊢; omega
                    · simp only [hS, hR, or_self, ↓reduceIte] at hRem' ⊢
                      by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] <;> omega
                exact ih resp qOn' qTot' qSend' qRecv' st'
                  (if isKeyIndOnlineQuery (.inr kq) then onCnt + 1 else onCnt) rem' cc'
                  hBO' hBT' hBS' hBR' hInv' hOnB' hSendB' hRecvB' hRemB')
              (by
                intro Δ ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL hSendQ
                  hStv hBuv hD1 hD2 hD3 hD4 hk
                have hLenS := hInv.spks_le_MSpk
                have hRPos : 0 < remChal := hRemPosS hSendQ
                have hDec1 : decAmt = 1 := by simp [decAmt, hSendQ]
                simp only [hkdfPrfInitPlug, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval, Env.get,
                  HExt.wk, hStv, hBuv, stSpks, stKeys, ActiveCoreState.toV, buPqspkB, bundleV,
                  ePbEq, pqOp, sePqPk, wkE_eval, pqAtomicOps, AtomicPureOp.eval]
                rw [List.take_of_length_le (by simpa using hLenS :
                  (st.spkBundles.map fun p => (p.1, p.2.toV)).length ≤ activeMSpk S b),
                  list_find?_map]
                simp only [ActiveSpk.toV]
                cases hFindB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
                | none =>
                    simp only [Option.map_none, simulateQ_bind, StateT.run_bind,
                      bind_assoc]
                    rw [sim_sampBytes32 (C := hkdfPrfOracle) P prfImpl]
                    simp only [StateT.run_lift, bind_assoc, pure_bind]
                    congr 1; funext coins
                    rw [sim_qPrim (C := hkdfPrfOracle) P prfImpl]
                    simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get,
                      hBuv, bundleV, pure_bind]
                    cases hEnc : P.kemEncaps bu.pqspkB coins with
                    | none =>
                        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                        exact hk none remChal cCache (Nat.sub_le _ _) (by simp)
                    | some pair =>
                        rcases pair with ⟨ss, ct⟩
                        simp only [simulateQ_bind, StateT.run_bind,
                          simulateQ_pure, StateT.run_pure, pure_bind]
                        rw [sim_deriveRealHkdfC (C := hkdfPrfOracle) P prfImpl]
                        simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                          stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
                        exact hk (some (ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache))
                          remChal cCache (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _)
                | some bHit =>
                    rcases bHit with ⟨bKey, bE⟩
                    have hSlotsLen : bE.revSlots.length ≤ activeMSend S b :=
                      hInv.slotsLen (bKey, bE) (List.mem_of_find?_eq_some hFindB)
                    simp only [Option.map_some, Expr.eval, Env.get,
                      seSlots, ActiveSpk.toV, stSendCnt, stCtrs, stCtrl, hStv, ActiveCoreState.toV,
                      pure_bind, ksSIdx]
                    rw [List.take_of_length_le (by simpa using hSlotsLen :
                      (bE.revSlots.map ActiveKemSlot.toV).length ≤ activeMSend S b),
                      list_find?_map]
                    have hFindSlEq : (bE.revSlots.find? fun x => decide (x.toV.1 = st.sendCnt)) =
                        (bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt) := rfl
                    rw [hFindSlEq]
                    cases hFindSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                    | none =>
                        simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
                        exact hk none remChal cCache (Nat.sub_le _ _) (by simp)
                    | some slot =>
                        simp only [Option.map_some, Expr.eval, Env.get,
                          ksCt, ActiveKemSlot.toV]
                        rw [eFirstSlot_eval (activeMSend S b) _ _ _ bE.revSlots
                          (by simp [Expr.eval, Env.get]) hSlotsLen]
                        simp only [Expr.eval, Env.get]
                        cases hMin : activeFirstSlot bE.revSlots slot.ct with
                        | none =>
                            simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
                            exact hk none remChal cCache (Nat.sub_le _ _) (by simp)
                        | some slotMin =>
                            simp only [Option.map_some, Expr.eval, Env.get,
                              seBIdx, ksRandSs, ActiveKemSlot.toV,
                              simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
                              pure_bind, bind_assoc]
                            exact sim_evalSlotKdfPrfC P b bBit ssChal _ _ _ _ _ _ _ _ _
                              st bStar sStar ([], [], []) onCnt remChal
                              bE.bIdx slotMin.sIdx slotMin.randSs d1 d2 d3 d4? cCache
                              (by simpa [wkV, Env.get, HExt.wk] using hStv) rfl rfl rfl
                              (by simpa [wkV, Env.get, HExt.wk] using hD1)
                              (by simpa [wkV, Env.get, HExt.wk] using hD2)
                              (by simpa [wkV, Env.get, HExt.wk] using hD3)
                              (by simpa [wkV, Env.get, HExt.wk] using hD4)
                              hInv.prf_le_MSess hRPos
                              (fun res cc' => kD (some (slot.ct, res)) cc')
                              (fun res cc' => kL (some (slot.ct, res.1, res.2)) cc')
                              (fun dk cache' rem' cc' hRem' hCLen =>
                                hk (some (slot.ct, dk, cache')) rem' cc' (hDec1 ▸ hRem')
                                  (fun _ _ _ h => by cases h; exact hCLen)))
              (by
                intro Δ ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL hRecvQ
                  hStv hBEv hHv hD1 hD2 hD3 hD4 hbSlots hk
                have hRPos : 0 < remChal := hRemPosR hRecvQ
                have hDec1 : decAmt = 1 := by simp [decAmt, hRecvQ]
                simp only [hkdfPrfDecPlug, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval, Env.get,
                  HExt.wk]
                rw [eFirstSlot_eval (activeMSend S b) _ _ _ bE.revSlots
                  (by simp [seSlots, Expr.eval, hBEv, ActiveSpk.toV]) hbSlots]
                simp only [hdKemCt, Expr.eval, hHv, hdrV]
                cases hMin : activeFirstSlot bE.revSlots hdr.kemCt with
                | none =>
                    simp only [Option.map_none, simulateQ_bind, StateT.run_bind]
                    rw [sim_qPrim (C := hkdfPrfOracle) P prfImpl]
                    simp only [primImpl, PTag.enc, PTag.dec, sePqSk, Expr.eval,
                      hBEv, hHv, ActiveSpk.toV, hdrV, pure_bind]
                    cases hDec : P.kemDecaps bE.pqSk hdr.kemCt with
                    | none =>
                        simp only [Expr.eval, Env.get, hStv, stRemChal,
                          stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV, simulateQ_pure,
                          StateT.run_pure, pure_bind]
                        exact hk (none, st.prfCache) remChal cCache (Nat.sub_le _ _)
                          (fun _ => le_rfl) (by simp)
                    | some ss =>
                        simp only [simulateQ_bind, StateT.run_bind]
                        rw [sim_deriveRealHkdfC (C := hkdfPrfOracle) P prfImpl]
                        simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv,
                          stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
                        exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
                          remChal cCache (Nat.sub_le _ _) (by simp) (fun _ _ => Nat.le_succ _)
                | some slotMin =>
                    simp only [Option.map_some, Expr.eval, Env.get,
                      seBIdx, ksSIdx, ksRandSs, hBEv, ActiveSpk.toV, ActiveKemSlot.toV,
                      simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
                      pure_bind, bind_assoc]
                    exact sim_evalSlotKdfPrfC P b bBit ssChal _ _ _ _ _ _ _ _ _
                      st bStar sStar ([], [], []) onCnt remChal
                      bE.bIdx slotMin.sIdx slotMin.randSs d1 d2 d3 d4? cCache
                      (by simpa [wkV, Env.get, HExt.wk] using hStv) rfl rfl rfl
                      (by simpa [wkV, Env.get, HExt.wk] using hD1)
                      (by simpa [wkV, Env.get, HExt.wk] using hD2)
                      (by simpa [wkV, Env.get, HExt.wk] using hD3)
                      (by simpa [wkV, Env.get, HExt.wk] using hD4)
                      hInv.prf_le_MSess hRPos
                      (fun res cc' => kD (some res.1, res.2) cc')
                      (fun res cc' => kL (some res.1, res.2) cc')
                      (fun dk cache' rem' cc' hRem' hCLen =>
                        hk (some dk, cache') rem' cc' (hDec1 ▸ hRem') (by simp)
                          (fun _ _ => hCLen)))
            rw [simulateQ_bind, StateT.run_bind]
            have hLeanStep : (leanImpl (.inr kq)).run (st, cCache) =
                (activePrfChalStep P (activeMSend S b) roMode allowRevealDh
                  bStar sStar bBit ssChal kq st).run cCache >>= fun p => pure (p.1.1, p.1.2, p.2) := rfl
            rw [hLeanStep]
            refine Eq.trans hStep ?_
            simp only [activePrfChalStep, bind_assoc, pure_bind]
  -- Outer `evalDist` assembly
  unfold hkdfPrfExp dslHkdfPrfAdv CostedReduction.eval activePrfChalRun
  dsimp only
  refine EvalDistEq.bind_right ($ᵗ Bool) fun bBit => ?_
  have hMaxSpk : max (activeMSpk S b) 1 = activeMSpk S b := Nat.max_eq_left hSpkPos
  have hMaxSend : max (activeMSend S b) 1 = activeMSend S b := Nat.max_eq_left hSendPos
  have hInner : ∀ ssChal : Bytes,
      let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
        fun q => do
          if bBit then return P.hkdfDerive96 (q.buildIkm ssChal)
          else
            let cache ← get
            match cache.find? fun (q', _) => q' == q with
            | some (_, dk) => return dk
            | none =>
                let dk ← liftM sampleDRKey96
                set ((q, dk) :: cache)
                return dk
      (do
        let (b', _) ← (simulateQ ((primBaseImpl P).liftTarget
            (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) + prfImpl)
          (do
            let (aIn, st0) ← (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init.eval (.cons () .nil)
            let (b', st') ← (simulateQ (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).impl A.1.run).run st0
            (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).finish.eval (.cons st' (.cons b' .nil)))).run []
        return (b' == bBit)) =ᵈ
      (do
        let k ← sampleFin (activeMSpk S b * activeMSend S b)
        let secb ← $ᵗ Bool
        let (b', finalSt, _) ←
          (simulateQ (activePrfChalImpl P (activeMSend S b) roMode allowRevealDh
            (k.val / activeMSend S b) (k.val % activeMSend S b) bBit ssChal) A.1.run).run
            (ActiveCoreState.empty S secb, [])
        let z ← (if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
        pure (z == bBit)) := by
    intro ssChal
    dsimp only
    let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
      fun q => do
        if bBit then return P.hkdfDerive96 (q.buildIkm ssChal)
        else
          let cache ← get
          match cache.find? fun (q', _) => q' == q with
          | some (_, dk) => return dk
          | none =>
              let dk ← liftM sampleDRKey96
              set ((q, dk) :: cache)
              return dk
    let fBody : Nat → Nat → Bool → ProbComp Bool := fun bStar sStar secb =>
      (simulateQ (activePrfChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar bBit ssChal)
        A.1.run).run (ActiveCoreState.empty S secb, []) >>=
      fun p => (if activeAllTestedClean hybridCheck p.2.1 then pure (p.1 == secb) else $ᵗ Bool) >>=
      fun z => pure (z == bBit)
    have hUnfold :
        (do
          let (b', _) ← (simulateQ ((primBaseImpl P).liftTarget
              (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) + prfImpl)
            (do
              let (aIn, st0) ← (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init.eval (.cons () .nil)
              let (b', st') ← (simulateQ (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).impl A.1.run).run st0
              (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).finish.eval (.cons st' (.cons b' .nil)))).run []
          return (b' == bBit)) =
        (do
          let secb ← $ᵗ Bool
          let bStar ← sampleIndex (activeMSpk S b)
          let sStar ← sampleIndex (activeMSend S b)
          fBody bStar sStar secb) := by
      change ((simulateQ (chalFullImpl P prfImpl) _).run [] >>= fun p => pure (p.1 == bBit)) = _
      rw [simulateQ_bind, StateT.run_bind]
      have hInit :
          (simulateQ (chalFullImpl P prfImpl)
            ((hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init.eval (.cons () .nil))).run [] =
          (do
            let secb ← $ᵗ Bool
            let bStar ← sampleIndex (activeMSpk S b)
            let sStar ← sampleIndex (activeMSend S b)
            pure (((), (ActiveCoreState.empty S secb).toV bStar sStar
              ([], [], []) 0 (hndlHkdfPrfQueryBudget S b)), [])) := by
        simp only [hndlHkdfPrfActiveRed, hndlHkdfPrfInitC, bindV, Comp.eval, simulateQ_bind,
          StateT.run_bind]
        refine Eq.trans (congrArg (· >>= _) (sim_sampBool_prf P prfImpl _ [])) ?_
        simp only [bind_assoc, pure_bind]
        refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
        refine Eq.trans (congrArg (· >>= _) (sim_sampIndex_prf P prfImpl _ _ [])) ?_
        rw [hMaxSpk]; simp only [bind_assoc, pure_bind]
        refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
        refine Eq.trans (congrArg (· >>= _) (sim_sampIndex_prf P prfImpl _ _ [])) ?_
        rw [hMaxSend]; simp only [bind_assoc, pure_bind]
        refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
        simp [mkState, eEmptyPb, pqOp, pqAtomicOps, AtomicPureOp.eval, hv, Expr.eval, Env.get,
          HExt.wk, ActiveCoreState.empty, ActiveCoreState.toV, simulateQ_pure, StateT.run_pure]
      rw [hInit]
      simp only [bind_assoc, pure_bind]
      refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
      refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
      refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
      have hRun := hSim bBit ssChal bStar sStar A.1.run
        b.q_on b.q_total S.N_send_tot S.N_recv_tot (ActiveCoreState.empty S secb) 0
        (hndlHkdfPrfQueryBudget S b) []
        A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1
        (CoreCapInv.empty S b secb)
        (by simp [activeMOn])
        (by simp [ActiveCoreState.empty, activeMSend, activeMOn])
        (by simp [ActiveCoreState.empty, activeMRecv, activeMOn])
        (by simp [hndlHkdfPrfQueryBudget, Setup.N_sess_tot])
      have hEq1 := congrArg (fun m => m >>= fun p => pure (p.1 == bBit)) hRun
      simp only [bind_assoc, pure_bind] at hEq1
      refine Eq.trans hEq1 ?_
      have hPres : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
          (st : ActiveCoreState S) (cc : List (HkdfPrfQuery × DRKey))
          (p : Bool × ActiveCoreState S × List (HkdfPrfQuery × DRKey)),
          p ∈ support ((simulateQ (activePrfChalImpl P (activeMSend S b) roMode allowRevealDh
            bStar sStar bBit ssChal) oa).run (st, cc)) → p.2.1.secb = st.secb := by
        intro oa
        induction oa using OracleComp.inductionOn with
        | pure a => intro st cc p hp; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
        | query_bind q k ih =>
            intro st cc p hp
            rw [simulateQ_bind, simulateQ_query] at hp
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              StateT.run_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨⟨r, st₁, cc₁⟩, h1, h2⟩
            have hStepSec : st₁.secb = st.secb := by
              cases q with
              | inl u =>
                  change (r, st₁, cc₁) ∈ support ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
                    fun v => pure (v, st, cc)) at h1
                  simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
                  rcases h1 with ⟨_, _, hEq⟩; cases hEq; rfl
              | inr kq =>
                  dsimp only [activePrfChalImpl, QueryImpl.add_apply_inr, activePrfChalStep,
                    StateT.run, StateT.mk] at h1
                  simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
                  rcases h1 with ⟨⟨⟨_, st'⟩, _⟩, hD, hEq⟩; cases hEq
                  exact activeDispatch_preserves_secb hD
            exact (ih r st₁ cc₁ p h2).trans hStepSec
      refine bind_congr_of_forall_mem_support _ fun p hp => ?_
      rw [hPres A.1.run (ActiveCoreState.empty S secb) [] p hp]
      rfl
    rw [hUnfold]
    have hSw1 := evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool)
      (sampleIndex (activeMSpk S b)) fun secb bStar =>
        sampleIndex (activeMSend S b) >>= fun sStar => fBody bStar sStar secb
    have hSw2 := EvalDistEq.bind_right (sampleIndex (activeMSpk S b)) fun bStar =>
      evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool)
        (sampleIndex (activeMSend S b)) (fun secb sStar => fBody bStar sStar secb)
    have hProd := evalDistEq_sampleIndex_prod hSpkPos hSendPos
      (fun bStar sStar => ($ᵗ Bool : ProbComp Bool) >>= fun secb => fBody bStar sStar secb)
    exact (hSw1.trans hSw2).trans hProd
  refine (EvalDistEq.bind_right sampleBytes32 hInner).trans ?_
  exact (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin (activeMSpk S b * activeMSend S b)) _).trans
    (EvalDistEq.bind_right (sampleFin (activeMSpk S b * activeMSend S b)) fun k => by
      simp only [bind_assoc]; rfl)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval
