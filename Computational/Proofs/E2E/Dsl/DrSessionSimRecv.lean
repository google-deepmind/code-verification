/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSimHooks -- proof-setup: allow-public-import
import Computational.Proofs.E2E.ComposedBinaryLinkV1
import Computational.Proofs.E2E.Dsl.ClampsLossless
public import Computational.Proofs.E2E.Dsl.SmReachInvParty -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import

/-!
# Double Ratchet + SPQR V1 Receive Simulator

Constructs the `ReductionDsl` receive subprogram `drReceiveC` over `e2eOps` (parameterized by
`SpqrDslHooks`), bounds its query count and static cost, and proves `Comp.eval` agreement with
`Params.receive` and `sessionSchemeFixedSpk.receive` under `PartyReachInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.DrSessionSimRecv

open Computational.Proofs.E2E.Dsl.ClampsLossless (e2ePureOps_eval_signalMsgParse_lossless)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (SpqrDslHooks advanceSingleChainC
  advanceSingleChainC_cost_le advanceSingleChainC_eval_iterate advanceSingleChainC_queries
  boolToParty_partyToBool_eq chainAdvStepFn_iterate_eq_advanceChain chainKey_messageKeys_seed_len
  cost_expectedAddrsE_le cost_findChainWithIdx5E_le cost_getDZero5E_le cost_pushEvict5E_le
  cost_replaceFirstChain5E_le cost_sessionVersionEffE cost_takeSkippedFromListE_le
  decodeMsgKey_encodeMsgKey decodeRecvChains_encodeRecvChains decodeSenderChain
  decodeSenderChain_encodeSenderChain encodeChainKey encodeMsgKey encodeRecvChain encodeSenderChain
  eval_expectedAddrsE eval_findChainWithIdx5E eval_getDZero5E eval_pushEvict5E
  eval_replaceFirstChain5E eval_sessionVersionEffE eval_takeSkippedFromListE expectedAddrsE
  findChainWithIdx5E getDZero5E ghostJoinEval_eq_of_le ghostSplitEval_eq_of_le gpCEps gpEp gpIsB
  gpLocId gpMk gpPqSt gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer privateKey_roundtrip pushEvict5E
  replaceFirstChain5E salt_roundtrip sessionVersionEffE storeSkipped_trim_eq_take2000
  takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp
  e2ePureOp eval_e2eCryptoOp eval_e2ePureOp)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey Crypto GhostState IdentityKey KeyPair
  MessageKeyGenerator Mut PrivateKey PublicKey RatchetState ReceiverChain SessionState ShaCompress
  SignalMessage SignalProtocolError TripleRatchet aesCbcDecrypt liftE maxForwardJumps
  maxReceiverChains rootCreateChain zoom)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr sessionSchemeFixedSpk)
open CryptoVerification.E2E.Costed (B BV128 BV256 E2ECryptoOp E2EPureOp GhostStT IdKey PK PlainT
  U32 U8 drRecvChainT drSenderChainT e2eCryptoOps e2eOps e2eSig ghostPartsT ghostSplitEval
  partyToBool signalParsedT)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open ReductionDsl (Comp Env Expr Iface Ty bits)

section RecvProgram

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "S" => e2eSig ℓ
local notation "OO" => e2eOps ℓ P C K decT encT

/-! ## Stages of `drReceiveC` -/

@[expose, reducible] def drRecvOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT)))

@[expose, reducible] def drRecvMsgT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod PK (.prod U32 (.prod (B 32) (B 32)))

@[expose, reducible] def drRecvPreT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .opt (.prod ghostPartsT (.prod IdKey (drRecvMsgT ℓ)))

@[expose, reducible] def drRatchetMidT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod BV256 (.prod U32 (.prod (.opt drSenderChainT)
    (.prod (.list drRecvChainT) (.prod .nat (.prod .nat (.list .nat))))))

@[expose, reducible] def drChainActiveT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.prod BV256 U32) (.list (.prod BV256 U32))

@[expose, reducible] def drRecvSetupOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .opt (.prod (drRatchetMidT ℓ) (drChainActiveT ℓ))

@[expose, reducible] def drRecvConsumeOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .opt (.prod (.prod BV256 U32) (.list drRecvChainT))

@[expose] def drRecvPreE {Γ : List (Ty S)} (gE : Expr OO Γ GhostStT) (cE : Expr OO Γ (B 32)) :
    Expr OO Γ (drRecvPreT ℓ) :=
  .letE (.pair gE cE)
    (.caseOpt (e2ePureOp .signalMsgParse (.snd .v0))
      .none
      (.letE (e2ePureOp .ghostStateSplit (.fst .v1))
        (let parts : Expr OO _ ghostPartsT := .v0
         let parsed : Expr OO _ signalParsedT := .v1
         let msgVer : Expr OO _ U8 := .fst (.fst parsed)
         .ite (.eqN (e2ePureOp .u32ToNat (sessionVersionEffE (gpVer parts)))
                    (e2ePureOp .u8ToNat msgVer))
           (.caseOpt (gpRemId parts)
             .none
             (.some (.pair .v1
               (.pair .v0
                 (.pair (.fst (.snd (.fst .v2)))
                   (.pair (.fst (.snd (.snd (.fst .v2))))
                     (.pair (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
           .none)))

theorem cost_drRecvPreE_le {Γ : List (Ty S)} (gE : Expr OO Γ GhostStT) (cE : Expr OO Γ (B 32)) :
    (drRecvPreE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) gE cE).cost ≤
      gE.cost + cE.cost + 200 + (ℓ / 32 + 1) := by
  simp only [drRecvPreE, gpVer, gpRemId, cost_sessionVersionEffE, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, cost_e2ePureOp, E2EPureOp.cost]
  omega

@[expose] def drRecvDhStepE {Γ : List (Ty S)}
    (partsE : Expr OO Γ ghostPartsT)
    (theirE : Expr OO Γ PK)
    (rcCoinsE : Expr OO Γ BV256) :
    Expr OO Γ (drRecvSetupOutT ℓ) :=
  .letE (.pair partsE (.pair theirE rcCoinsE))
    (.caseOpt (gpSc (.fst .v0))
      .none
      (.caseOpt
        (e2eCryptoOp .sessionRootCreateChain
          (.pair (gpRk (.fst .v1)) (.pair (.fst (.snd .v1)) (.snd (.fst .v0)))))
        .none
        (.letE (e2eCryptoOp .sessionKeyPairGen (.snd (.snd .v2)))
          (.caseOpt
            (e2eCryptoOp .sessionRootCreateChain
              (.pair (.fst .v1) (.pair (.fst (.snd .v3)) (.snd .v0))))
            .none
            (let p2 : Expr OO _ (.prod BV256 BV256) := .v0
             let newKp : Expr OO _ (.prod PK BV256) := .v1
             let p1 : Expr OO _ (.prod BV256 BV256) := .v2
             let sc : Expr OO _ drSenderChainT := .v3
             let top : Expr OO _ (.prod ghostPartsT (.prod PK BV256)) :=
               .var (.succ (.succ (.succ (.succ .zero))))
             let parts : Expr OO _ ghostPartsT := .fst top
             let their : Expr OO _ PK := .fst (.snd top)
             let scIdx : Expr OO _ U32 := .snd (.snd sc)
             let zero32 : Expr OO _ U32 := e2ePureOp (.u32Lit 0#32) .unit
             let one32 : Expr OO _ U32 := e2ePureOp (.u32Lit 1#32) .unit
             let prevCtr' : Expr OO _ U32 :=
               .ite (e2ePureOp .u32Eq (.pair scIdx zero32))
                 zero32
                 (e2ePureOp .u32Sub (.pair scIdx one32))
             let recvCk : Expr OO _ (.prod BV256 U32) := .pair (.snd p1) zero32
             let sendCk : Expr OO _ (.prod BV256 U32) := .pair (.snd p2) zero32
             let newRc : Expr OO _ drRecvChainT := .pair their (.pair (.some recvCk) .nil)
             let rcs1 : Expr OO _ (.list drRecvChainT) := pushEvict5E (gpRcs parts) newRc
             let sc?' : Expr OO _ (.opt drSenderChainT) := .some (.pair newKp sendCk)
             let ep1 : Expr OO _ .nat := .add (gpEp parts) (.nat 1)
             let cEps' : Expr OO _ (.list .nat) := pushEvict5E (gpCEps parts) ep1
             let mid : Expr OO _ (drRatchetMidT ℓ) :=
               .pair (.fst p2) (.pair prevCtr' (.pair sc?' (.pair rcs1 (.pair ep1 (.pair ep1 cEps')))))
             let active : Expr OO _ (drChainActiveT ℓ) := .pair recvCk .nil
             .some (.pair mid active))))))

theorem cost_drRecvDhStepE_le {Γ : List (Ty S)}
    (partsE : Expr OO Γ ghostPartsT)
    (theirE : Expr OO Γ PK)
    (rcCoinsE : Expr OO Γ BV256) :
    (drRecvDhStepE partsE theirE rcCoinsE).cost ≤
      partsE.cost + theirE.cost + rcCoinsE.cost + 550 := by
  have hb1 : bits 1 = 1 := by decide
  simp only [drRecvDhStepE, gpSc, gpRk, gpRcs, gpEp, gpCEps, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, cost_e2ePureOp, cost_e2eCryptoOp,
    E2EPureOp.cost, E2ECryptoOp.cost, hb1]
  grw [cost_pushEvict5E_le, cost_pushEvict5E_le]
  simp only [Expr.cost, cost_e2ePureOp, E2EPureOp.cost]
  omega

@[expose] def drRecvChainSetupE {Γ : List (Ty S)}
    (partsE : Expr OO Γ ghostPartsT)
    (theirE : Expr OO Γ PK)
    (rcCoinsE : Expr OO Γ BV256) :
    Expr OO Γ (drRecvSetupOutT ℓ) :=
  .letE (.pair partsE (.pair theirE rcCoinsE))
    (.letE (findChainWithIdx5E (gpRcs (.fst .v0)) (.fst (.snd .v0)))
      (.caseOpt (.snd .v0)
        (drRecvDhStepE (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)))
        (.caseOpt (.fst (.snd .v0))
          .none
          (let ckEnc : Expr OO _ (.prod BV256 U32) := .v0
           let rcEnc : Expr OO _ drRecvChainT := .v1
           let found : Expr OO _ (.prod .nat (.opt drRecvChainT)) := .v2
           let top : Expr OO _ (.prod ghostPartsT (.prod PK BV256)) := .v3
           let parts : Expr OO _ ghostPartsT := .fst top
           let tOut : Expr OO _ .nat := getDZero5E (gpCEps parts) (.fst found)
           let mid : Expr OO _ (drRatchetMidT ℓ) :=
             .pair (gpRk parts)
               (.pair (gpPrevCtr parts)
                 (.pair (gpSc parts)
                   (.pair (gpRcs parts)
                     (.pair (gpEp parts)
                       (.pair tOut (gpCEps parts))))))
           let active : Expr OO _ (drChainActiveT ℓ) := .pair ckEnc (.snd (.snd rcEnc))
           .some (.pair mid active)))))

theorem cost_drRecvChainSetupE_le {Γ : List (Ty S)}
    (partsE : Expr OO Γ ghostPartsT)
    (theirE : Expr OO Γ PK)
    (rcCoinsE : Expr OO Γ BV256) :
    (drRecvChainSetupE partsE theirE rcCoinsE).cost ≤
      partsE.cost + theirE.cost + rcCoinsE.cost + 800 := by
  simp only [drRecvChainSetupE, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  grw [cost_findChainWithIdx5E_le, cost_drRecvDhStepE_le, cost_getDZero5E_le]
  simp only [Expr.cost]
  omega

@[expose] def drRecvTakeSkippedE {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ)) :
    Expr OO Γ (drRecvConsumeOutT ℓ) :=
  .letE (.pair (.pair theirE msgCtrE) (.pair rcs1E activeE))
    (.letE (takeSkippedFromListE (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))
      (.caseOpt (.fst .v0)
        .none
        (let keyEnc : Expr OO _ (.prod BV256 U32) := .v0
         let remMks : Expr OO _ (.list (.prod BV256 U32)) := .snd .v1
         let top : Expr OO _ (.prod (.prod PK U32) (.prod (.list drRecvChainT) (drChainActiveT ℓ))) :=
           .v2
         let their : Expr OO _ PK := .fst (.fst top)
         let rcs1 : Expr OO _ (.list drRecvChainT) := .fst (.snd top)
         let chainCk : Expr OO _ (.prod BV256 U32) := .fst (.snd (.snd top))
         let newRc : Expr OO _ drRecvChainT := .pair their (.pair (.some chainCk) remMks)
         .some (.pair keyEnc (replaceFirstChain5E rcs1 their newRc)))))

theorem cost_drRecvTakeSkippedE_le {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ)) :
    (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE).cost ≤
      theirE.cost + msgCtrE.cost + rcs1E.cost + activeE.cost + 44300 := by
  simp only [drRecvTakeSkippedE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  grw [cost_takeSkippedFromListE_le, cost_replaceFirstChain5E_le]
  simp only [Expr.cost]
  omega

@[expose] def drRecvAfterAdvE {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (advPairE : Expr OO Γ (drChainActiveT ℓ)) :
    Expr OO Γ (drRecvConsumeOutT ℓ) :=
  .letE (.pair theirE (.pair rcs1E advPairE))
    (.caseOpt (e2eCryptoOp .chainStep (.fst (.snd (.snd .v0))))
      .none
      (let stepOut : Expr OO _ (.prod (.prod BV256 U32) BV256) := .v0
       let top : Expr OO _ (.prod PK (.prod (.list drRecvChainT) (drChainActiveT ℓ))) := .v1
       let their : Expr OO _ PK := .fst top
       let rcs1 : Expr OO _ (.list drRecvChainT) := .fst (.snd top)
       let ckOut : Expr OO _ (.prod BV256 U32) := .fst (.snd (.snd top))
       let mksAfter : Expr OO _ (.list (.prod BV256 U32)) := .snd (.snd (.snd top))
       let ckNext : Expr OO _ (.prod BV256 U32) := .fst stepOut
       let mkGenEnc : Expr OO _ (.prod BV256 U32) := .pair (.snd stepOut) (.snd ckOut)
       let newRc : Expr OO _ drRecvChainT := .pair their (.pair (.some ckNext) mksAfter)
       .some (.pair mkGenEnc (replaceFirstChain5E rcs1 their newRc))))

theorem cost_drRecvAfterAdvE_le {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (advPairE : Expr OO Γ (drChainActiveT ℓ)) :
    (drRecvAfterAdvE theirE rcs1E advPairE).cost ≤
      theirE.cost + rcs1E.cost + advPairE.cost + 220 := by
  simp only [drRecvAfterAdvE, Expr.cost, Expr.v0, Expr.v1, cost_e2eCryptoOp, E2ECryptoOp.cost]
  grw [cost_replaceFirstChain5E_le]
  simp only [Expr.cost]
  omega

@[expose] def drRecvConsumeC {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ)) :
    Comp OO I Γ (drRecvConsumeOutT ℓ) :=
  .bind (.ret (.pair (.pair theirE msgCtrE) (.pair rcs1E activeE)))
    (.ite (e2ePureOp .u32Lt (.pair (.snd (.fst .v0)) (.snd (.fst (.snd (.snd .v0))))))
      (.ret (drRecvTakeSkippedE
        (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))))
      (.ite
        (.lt (.nat 25000)
          (e2ePureOp .u32ToNat
            (e2ePureOp .u32Sub (.pair (.snd (.fst .v0)) (.snd (.fst (.snd (.snd .v0))))))))
        (.ret .none)
        (.bind
          (advanceSingleChainC I
            (.fst (.snd (.snd .v0)))
            (.snd (.snd (.snd .v0)))
            (.snd (.fst .v0)))
          (.caseOpt .v0
            (.ret .none)
            (.ret (drRecvAfterAdvE
              (.fst (.fst .v2))
              (.fst (.snd .v2))
              .v0))))))

theorem drRecvConsumeC_queries {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I theirE msgCtrE rcs1E activeE).queries w ws = 0 := by
  simp [drRecvConsumeC, Comp.queries, advanceSingleChainC_queries]

theorem drRecvConsumeC_cost_le {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK)
    (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ)) :
    (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I theirE msgCtrE rcs1E activeE).cost ≤
      theirE.cost + msgCtrE.cost + rcs1E.cost + activeE.cost + 1000500 := by
  have hb : bits 25000 = 15 := by decide
  simp only [drRecvConsumeC, Comp.cost, Expr.cost, Expr.v0, Expr.v2, cost_e2ePureOp,
    E2EPureOp.cost, hb]
  grw [cost_drRecvTakeSkippedE_le, advanceSingleChainC_cost_le, cost_drRecvAfterAdvE_le]
  simp only [Expr.cost]
  omega

@[expose] def drRecvFinishE {Γ : List (Ty S)}
    (cE : Expr OO Γ (B 32))
    (partsE : Expr OO Γ ghostPartsT)
    (remIdE : Expr OO Γ IdKey)
    (msgCtrE : Expr OO Γ U32)
    (msgCtE : Expr OO Γ (B 32))
    (midE : Expr OO Γ (drRatchetMidT ℓ))
    (consOutE : Expr OO Γ (.prod (.prod BV256 U32) (.list drRecvChainT)))
    (pqOutE : Expr OO Γ (.prod (B 32) (.opt BV256))) :
    Expr OO Γ (drRecvOutT ℓ) :=
  .letE (.pair (.pair cE partsE)
          (.pair (.pair remIdE (.pair msgCtrE msgCtE))
            (.pair midE (.pair consOutE pqOutE))))
    (let top0 := .v0
     let mkGen0 : Expr OO _ (.prod BV256 U32) := .fst (.fst (.snd (.snd (.snd top0))))
     let pq0 : Expr OO _ (.prod (B 32) (.opt BV256)) := .snd (.snd (.snd (.snd top0)))
     .letE (e2eCryptoOp .deriveMsgKeys (.pair (.fst mkGen0) (.pair (.snd mkGen0) (.snd pq0))))
       (let mks : Expr OO _ (.prod BV256 (.prod BV256 (.prod BV128 U32))) := .v0
        let top1 := .v1
        let c1 : Expr OO _ (B 32) := .fst (.fst top1)
        let parts1 : Expr OO _ ghostPartsT := .snd (.fst top1)
        let rem1 : Expr OO _ IdKey := .fst (.fst (.snd top1))
        let msgCt1 : Expr OO _ (B 32) := .snd (.snd (.fst (.snd top1)))
        let cipherKey : Expr OO _ BV256 := .fst mks
        let macKey : Expr OO _ BV256 := .fst (.snd mks)
        let iv : Expr OO _ BV128 := .fst (.snd (.snd mks))
        let macOk : Expr OO _ .bool :=
          e2eCryptoOp .signalMsgVerifyMac
            (.pair c1 (.pair (expectedAddrsE (gpIsB parts1))
              (.pair rem1 (.pair (gpLocId parts1) macKey))))
        .ite macOk
          (.caseOpt (e2eCryptoOp .aes256CbcDec (.pair cipherKey (.pair iv msgCt1)))
            .none
            (let pt : Expr OO _ PlainT := .v0
             let top2 := .v2
             let parts2 : Expr OO _ ghostPartsT := .snd (.fst top2)
             let msgCtr2 : Expr OO _ U32 := .fst (.snd (.fst (.snd top2)))
             let mid2 : Expr OO _ (drRatchetMidT ℓ) := .fst (.snd (.snd top2))
             let rcs2 : Expr OO _ (.list drRecvChainT) := .snd (.fst (.snd (.snd (.snd top2))))
             let newPq2 : Expr OO _ (B 32) := .fst (.snd (.snd (.snd (.snd top2))))
             let rk' : Expr OO _ BV256 := .fst mid2
             let prevCtr' : Expr OO _ U32 := .fst (.snd mid2)
             let sc?' : Expr OO _ (.opt drSenderChainT) := .fst (.snd (.snd mid2))
             let cur' : Expr OO _ .nat := .fst (.snd (.snd (.snd (.snd mid2))))
             let tOut : Expr OO _ .nat := .fst (.snd (.snd (.snd (.snd (.snd mid2)))))
             let cEps' : Expr OO _ (.list .nat) := .snd (.snd (.snd (.snd (.snd (.snd mid2)))))
             let g' : Expr OO _ GhostStT :=
               e2ePureOp .ghostStateJoin
                 (gpMk (gpIsB parts2) (gpVer parts2) (gpLocId parts2) (gpRemId parts2)
                   rk' prevCtr' (.bool false) cur' cEps' sc?' rcs2 newPq2)
             let idxOut : Expr OO _ .nat := .add (e2ePureOp .u32ToNat msgCtr2) (.nat 1)
             .some (.pair g' (.pair tOut (.pair idxOut pt)))))
          .none))

theorem cost_drRecvFinishE_le {Γ : List (Ty S)}
    (cE : Expr OO Γ (B 32))
    (partsE : Expr OO Γ ghostPartsT)
    (remIdE : Expr OO Γ IdKey)
    (msgCtrE : Expr OO Γ U32)
    (msgCtE : Expr OO Γ (B 32))
    (midE : Expr OO Γ (drRatchetMidT ℓ))
    (consOutE : Expr OO Γ (.prod (.prod BV256 U32) (.list drRecvChainT)))
    (pqOutE : Expr OO Γ (.prod (B 32) (.opt BV256))) :
    (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE).cost ≤
      cE.cost + partsE.cost + remIdE.cost + msgCtrE.cost + msgCtE.cost +
        midE.cost + consOutE.cost + pqOutE.cost + 550 + 7 * (ℓ / 32 + 1) := by
  have hb1 : bits 1 = 1 := by decide
  simp only [drRecvFinishE, gpIsB, gpVer, gpLocId, gpRemId, gpMk, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, cost_e2ePureOp, cost_e2eCryptoOp,
    E2EPureOp.cost, E2ECryptoOp.cost, hb1]
  grw [cost_expectedAddrsE_le]
  simp only [Expr.cost]
  omega

/-- `ReductionDsl` simulator for `Params.receive` and `sessionSchemeFixedSpk.receive`. -/
@[expose] def drReceiveC (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256))) :
    Comp OO I Γ (drRecvOutT ℓ) :=
  .bind (.ret e)
    (.caseOpt (drRecvPreE (.fst .v0) (.fst (.snd .v0)))
      (.ret .none)
      (.caseOpt
        (drRecvChainSetupE
          (.fst .v0)
          (.fst (.snd (.snd .v0)))
          (.snd (.snd .v1)))
        (.ret .none)
        (.bind
          (drRecvConsumeC I
            (.fst (.snd (.snd .v1)))
            (.fst (.snd (.snd (.snd .v1))))
            (.fst (.snd (.snd (.snd (.fst .v0)))))
            (.snd .v0))
          (.caseOpt .v0
            (.ret .none)
            (.bind
              (hooks.recvC I
                (.pair
                  (gpPqSt (.fst .v3))
                  (.snd (.snd (.snd (.snd (.snd .v3)))))))
              (.caseOpt .v0
                (.ret .none)
                (.ret (drRecvFinishE
                  (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                  (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                  (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                  (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                  (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                  .v2
                  .v0))))))))

theorem drReceiveC_queries (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256)))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (drReceiveC hooks I e).queries w ws = 0 := by
  simp [drReceiveC, Comp.queries, drRecvConsumeC_queries, hooks.recvC_queries]

theorem drReceiveC_cost (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveC hooks I e).cost ≤ e.cost + 5104000 + 8 * (ℓ / 32 + 1) := by
  simp only [drReceiveC, gpPqSt, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  grw [cost_drRecvPreE_le, cost_drRecvChainSetupE_le, drRecvConsumeC_cost_le,
    hooks.recvC_cost, cost_drRecvFinishE_le]
  simp only [Expr.cost]
  omega

/-! ## Model `Mut.exec` and ratchet structural lemmas -/

private theorem mut_exec_bind_m {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    (m >>= f).exec s =
      match m.exec s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => (f a).exec s' := by
  unfold Mut.exec
  rw [ExceptT.run_bind, StateT.run_bind]
  rcases StateT.run (ExceptT.run m) s with ⟨err | val, s'⟩
  · rfl
  · rfl

private theorem mut_exec_get_bind {σ α : Type} (f : σ → Mut σ α) (s : σ) :
    (get >>= f).exec s = (f s).exec s := rfl

private theorem mut_exec_pure_bind {σ α β : Type} (a : α) (f : α → Mut σ β) (s : σ) :
    (pure a >>= f).exec s = (f a).exec s := rfl

private theorem mut_exec_zoom_m {σ τ α : Type} (proj : σ → τ) (inj : σ → τ → σ)
    (m : Mut τ α) (s : σ) :
    (zoom proj inj m).exec s =
      match m.exec (proj s) with
      | (.error e, t') => (.error e, inj s t')
      | (.ok a, t') => (.ok a, inj s t') := by
  unfold zoom
  rw [mut_exec_get_bind]
  rcases m.exec (proj s) with ⟨_ | _, _⟩
  · rfl
  · rfl

private theorem mut_exec_liftE_bind {σ α β : Type} (x : Except SignalProtocolError α)
    (f : α → Mut σ β) (s : σ) :
    (liftE x >>= f).exec s =
      match x with
      | .error e => (.error e, s)
      | .ok a => (f a).exec s := by
  rw [mut_exec_bind_m]
  cases x with
  | error _ => rfl
  | ok _ => rfl

private theorem tripleFromSessionState_exec {PQ : Type} [Inhabited PQ] (s : SessionState PQ) :
    TripleRatchet.fromSessionState.exec s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
         { s with
           receiverChains := []
           pqRatchetState := default })
      | some rem =>
        (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩,
              s.pqRatchetState, s.localIdentity, rem⟩,
         { s with
           receiverChains := []
           pqRatchetState := default }) := by
  rcases s with ⟨sv, lid, _ | rem, rk, pc, sc, rcs, ppk, pqs⟩
  · rfl
  · rfl

private theorem rootCreateChain_index_zero (C' : Crypto) (rk : BitVec 256) (their : PublicKey)
    (our : PrivateKey) {rk' : BitVec 256} {ck : ChainKey}
    (h : rootCreateChain C' rk their our = .ok (rk', ck)) :
    ck = ⟨ck.key, 0⟩ := by
  unfold rootCreateChain at h
  cases hcc : CryptoGames.Ratchet.createChain C'.F C'.X rk their.bytes our.bytes with
  | none =>
    rw [hcc] at h
    cases h
  | some p =>
    rw [hcc] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    rfl

private theorem findIdx?_append_singleton_of_forall_false {α : Type} (p : α → Bool) (y : α)
    (hy : p y = true) :
    ∀ (l : List α), (∀ x ∈ l, p x = false) →
      (l ++ [y]).findIdx? p = some l.length ∧ (l ++ [y])[l.length]? = some y
  | [], _ => by simp [hy]
  | a :: as, hall => by
    have ha := hall a List.mem_cons_self
    obtain ⟨ih1, _⟩ := findIdx?_append_singleton_of_forall_false p y hy as
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [List.findIdx?_cons, ha, ih1]

private theorem findIdx?_evict_pushed (rcs : List ReceiverChain) (their : PublicKey) (ck : ChainKey)
    (hlen : rcs.length ≤ 5)
    (hnone : rcs.findIdx? (fun c => c.senderRatchetKey == their) = none) :
    let rcNew : ReceiverChain := ⟨their, some ck, []⟩
    let rcs1 := RatchetState.evictReceiverChains (rcs ++ [rcNew])
    ∃ idx, rcs1.findIdx? (fun c => c.senderRatchetKey == their) = some idx ∧
      rcs1[idx]? = some rcNew := by
  intro rcNew rcs1
  have hrcs1_eq : rcs1 = rcs.drop ((rcs.length + 1) - 5) ++ [rcNew] := by
    dsimp only [rcs1, RatchetState.evictReceiverChains, maxReceiverChains]
    simp only [List.length_append, List.length_singleton]
    exact List.drop_append_of_le_length (by omega)
  have hall_false : ∀ c ∈ rcs.drop ((rcs.length + 1) - 5), (c.senderRatchetKey == their) = false :=
    fun c hc => List.findIdx?_eq_none_iff.mp hnone c (List.mem_of_mem_drop hc)
  obtain ⟨h1, h2⟩ := findIdx?_append_singleton_of_forall_false
    (fun c : ReceiverChain => c.senderRatchetKey == their) rcNew (beq_self_eq_true their)
    (rcs.drop ((rcs.length + 1) - 5)) hall_false
  exact ⟨(rcs.drop ((rcs.length + 1) - 5)).length, by rw [hrcs1_eq]; exact h1,
    by rw [hrcs1_eq]; exact h2⟩

private theorem findIdx?_set_same_srk (rcs : List ReceiverChain) (their : PublicKey)
    {i : ℕ} {rc : ReceiverChain} (rc' : ReceiverChain)
    (hfind : rcs.findIdx? (fun c => c.senderRatchetKey == their) = some i)
    (hget : rcs[i]? = some rc)
    (hsrk : rc'.senderRatchetKey = rc.senderRatchetKey) :
    (rcs.set i rc').findIdx? (fun c => c.senderRatchetKey == their) = some i := by
  obtain ⟨hi, hti, hlt⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
  subst hget
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨?_, ?_, ?_⟩
  · simp [hi]
  · simpa [hsrk] using hti
  · intro j hj
    rw [List.getElem_set_ne (Nat.ne_of_gt hj)]
    exact hlt j hj

private theorem advanceChain_preserves_slot (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) :
    ∀ (fuel : ℕ) (ck : ChainKey) (r : RatchetState) (chainIdx : ℕ) (rc : ReceiverChain),
      r.findReceiverChainIndex their = some chainIdx →
      r.receiverChains[chainIdx]? = some rc →
      rc.senderRatchetKey = their →
      rc.messageKeys.length ≤ 2000 →
      (∀ mk ∈ rc.messageKeys, mk.seed.length = 32) →
      ∀ {ckOut : ChainKey} {rOut : RatchetState},
        (RatchetState.advanceChain F their counter fuel ck).exec r = (.ok ckOut, rOut) →
        ∃ rcOut : ReceiverChain,
          rOut.findReceiverChainIndex their = some chainIdx ∧
          rOut.receiverChains[chainIdx]? = some rcOut ∧
          rcOut.senderRatchetKey = their ∧
          (∀ mk ∈ rcOut.messageKeys, mk.seed.length = 32) ∧
          rOut = { r with receiverChains := r.receiverChains.set chainIdx rcOut } := by
  have hbase : ∀ (ck : ChainKey) (r : RatchetState) (chainIdx : ℕ) (rc : ReceiverChain),
      r.findReceiverChainIndex their = some chainIdx →
      r.receiverChains[chainIdx]? = some rc →
      rc.senderRatchetKey = their →
      (∀ mk ∈ rc.messageKeys, mk.seed.length = 32) →
      ∀ {ckOut : ChainKey} {rOut : RatchetState},
        ((.ok ck : Except SignalProtocolError ChainKey), r) = (.ok ckOut, rOut) →
        ∃ rcOut : ReceiverChain,
          rOut.findReceiverChainIndex their = some chainIdx ∧
          rOut.receiverChains[chainIdx]? = some rcOut ∧
          rcOut.senderRatchetKey = their ∧
          (∀ mk ∈ rcOut.messageKeys, mk.seed.length = 32) ∧
          rOut = { r with receiverChains := r.receiverChains.set chainIdx rcOut } := by
    intro ck r chainIdx rc hfind hget hsrk hseed ckOut rOut hexec
    injection hexec with _ hr
    subst hr
    obtain ⟨hlt, hget'⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨rc, hfind, hget, hsrk, hseed, ?_⟩
    subst hget'
    simp [List.set_getElem_self]
  intro fuel
  induction fuel with
  | zero =>
    intro ck r chainIdx rc hfind hget hsrk _ hseed _ _ hexec
    exact hbase ck r chainIdx rc hfind hget hsrk hseed hexec
  | succ fuel ih =>
    intro ck r chainIdx rc hfind hget hsrk hmk_le hseed ckOut rOut hexec
    unfold RatchetState.advanceChain at hexec
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte] at hexec
      let rc1 : ReceiverChain := { rc with messageKeys := (ck.messageKeys F :: rc.messageKeys).take 2000 }
      let r1 : RatchetState := { r with receiverChains := r.receiverChains.set chainIdx rc1 }
      have hstore :
          (RatchetState.storeSkippedKey their (ck.messageKeys F)).exec r = (.ok (), r1) := by
        unfold RatchetState.storeSkippedKey
        rw [mut_exec_get_bind, hfind]
        dsimp only
        rw [hget]
        dsimp only
        rw [storeSkipped_trim_eq_take2000 _ (by simp; omega)]
        rfl
      rw [mut_exec_bind_m, hstore] at hexec
      dsimp only at hexec
      rw [mut_exec_liftE_bind] at hexec
      rcases hnext : ck.nextChainKey F with err | ck'
      · rw [hnext] at hexec
        cases hexec
      · rw [hnext] at hexec
        have hget1 : r1.receiverChains[chainIdx]? = some rc1 :=
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
        have hfind1 : r1.findReceiverChainIndex their = some chainIdx :=
          findIdx?_set_same_srk r.receiverChains their rc1 hfind hget rfl
        have hseed1 : ∀ mk ∈ rc1.messageKeys, mk.seed.length = 32 := fun mk hmk =>
          (List.mem_cons.mp (List.mem_of_mem_take hmk)).elim
            (fun h => h ▸ chainKey_messageKeys_seed_len F ck) (hseed mk)
        obtain ⟨rcOut, hfO, hgO, hsO, hseedO, hrO⟩ :=
          ih ck' r1 chainIdx rc1 hfind1 hget1 hsrk (List.length_take_le 2000 _) hseed1 hexec
        refine ⟨rcOut, hfO, hgO, hsO, hseedO, ?_⟩
        rw [hrO]
        dsimp only [r1]
        simp [List.set_set]
    · simp only [hlt, ↓reduceIte] at hexec
      exact hbase ck r chainIdx rc hfind hget hsrk hseed hexec

/-! ## Evaluation agreement with `Params.receive` -/

private theorem e2ePureOp_eval_u32ToNat (v : BitVec 32) :
    E2EPureOp.eval ℓ .u32ToNat v = v.toNat := rfl

private theorem e2ePureOp_eval_u8ToNat (v : BitVec 8) :
    E2EPureOp.eval ℓ .u8ToNat v = v.toNat := rfl

private theorem e2ePureOp_eval_u32Lit (v : BitVec 32) (u : Unit) :
    E2EPureOp.eval ℓ (.u32Lit v) u = v := rfl

private theorem e2ePureOp_eval_u32Eq (p : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Eq p = (p.1 == p.2) := by
  rcases p with ⟨_, _⟩; rfl

private theorem e2ePureOp_eval_u32Lt (p : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Lt p = decide (p.1 < p.2) := by
  rcases p with ⟨_, _⟩; rfl

private theorem e2ePureOp_eval_u32Sub (p : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Sub p = p.1 - p.2 := by
  rcases p with ⟨_, _⟩; rfl

private theorem e2ePureOp_eval_ghostStateJoin
    (parts : (E2EPureOp.dom ℓ .ghostStateJoin).denote) :
    E2EPureOp.eval ℓ .ghostStateJoin parts =
      CryptoVerification.E2E.Costed.ghostJoinEval parts := rfl

private theorem e2eCryptoOp_eval_sessionRootCreateChain
    (x : (E2ECryptoOp.dom ℓ .sessionRootCreateChain).denote) :
    E2ECryptoOp.eval ℓ P C K .sessionRootCreateChain x =
      match rootCreateChain C x.1 x.2.1 ⟨CryptoGames.Ratchet.keyToBytesVec32 x.2.2⟩ with
      | .ok (rk', ck) => some (rk', ck.key)
      | .error _ => none := by
  rcases x with ⟨_, _, _⟩; rfl

private theorem e2eCryptoOp_eval_sessionKeyPairGen (coins : BitVec 256) :
    E2ECryptoOp.eval ℓ P C K .sessionKeyPairGen coins =
      let kp := KeyPair.generate C coins
      (kp.publicKey, CryptoGames.HKDF.bytesToKey32 kp.privateKey.bytes.toList) := rfl

private theorem e2eCryptoOp_eval_chainStep
    (x : (E2ECryptoOp.dom ℓ .chainStep).denote) :
    E2ECryptoOp.eval ℓ P C K .chainStep x =
      let ckObj : ChainKey := { key := x.1, index := x.2 }
      match ChainKey.nextChainKey C.F ckObj with
      | .ok ckNext =>
        let mkGen := ChainKey.messageKeys C.F ckObj
        some ((ckNext.key, ckNext.index), CryptoGames.HKDF.bytesToKey32 mkGen.seed)
      | .error _ => none := by
  rcases x with ⟨_, _⟩; rfl

private theorem e2eCryptoOp_eval_deriveMsgKeys
    (x : (E2ECryptoOp.dom ℓ .deriveMsgKeys).denote) :
    E2ECryptoOp.eval ℓ P C K .deriveMsgKeys x =
      let saltVec? : CryptoGames.HKDF.Salt := x.2.2.map CryptoGames.Ratchet.keyToBytesVec32
      let mks := MessageKeyGenerator.generateKeys C.F ⟨keyToBytes32 x.1, x.2.1⟩ saltVec?
      (mks.cipherKey, (mks.macKey, (mks.iv, mks.counter))) := by
  rcases x with ⟨_, _, _⟩; rfl

private theorem e2eCryptoOp_eval_signalMsgVerifyMac
    (x : (E2ECryptoOp.dom ℓ .signalMsgVerifyMac).denote) :
    E2ECryptoOp.eval ℓ P C K .signalMsgVerifyMac x =
      match SignalMessage.tryFrom protoSignalCodec x.1 with
      | .ok m => m.verifyMacWithAddresses C.F x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      | .error _ => false := by
  rcases x with ⟨_, _, _, _, _⟩; rfl

private theorem e2eCryptoOp_eval_aes256CbcDec
    (x : (E2ECryptoOp.dom ℓ .aes256CbcDec).denote) :
    E2ECryptoOp.eval ℓ P C K .aes256CbcDec x =
      (aesCbcDecrypt C.D x.1 x.2.1 x.2.2).map (padOrTruncatePlain ℓ) := by
  rcases x with ⟨_, _, _⟩; rfl

private theorem eval_drRecvChainSetupE {Γ : List (Ty S)}
    (partsE : Expr OO Γ ghostPartsT) (theirE : Expr OO Γ PK) (rcCoinsE : Expr OO Γ BV256)
    (ρ : Env Γ) {g : GhostState Bytes}
    (hg : PartyReachInv C K g)
    (hparts : partsE.eval ρ = ghostSplitEval (ℓ := ℓ) g) :
    let their := theirE.eval ρ
    let rc := rcCoinsE.eval ρ
    let r0 : RatchetState :=
      ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
       g.session.previousCounter, maxForwardJumps⟩
    match (RatchetState.ensureReceiverChain C their rc).exec r0 with
    | (.error _, _) => (drRecvChainSetupE partsE theirE rcCoinsE).eval ρ = none
    | (.ok ck, r1) =>
      ∃ (chainIdx : ℕ) (rcAct : ReceiverChain) (cur' tOut : ℕ) (cEps' : List ℕ),
        (drRecvChainSetupE partsE theirE rcCoinsE).eval ρ =
          some ((r1.rootKey,
                 (r1.previousCounter,
                  (r1.senderChain.map (encodeSenderChain (ℓ := ℓ)),
                   (r1.receiverChains.map (encodeRecvChain (ℓ := ℓ)),
                    (cur', (tOut, cEps')))))),
                ((ck.key, ck.index), rcAct.messageKeys.map encodeMsgKey)) ∧
        r1.findReceiverChainIndex their = some chainIdx ∧
        r1.receiverChains[chainIdx]? = some rcAct ∧
        rcAct.senderRatchetKey = their ∧
        rcAct.chainKey = some ck ∧
        rcAct.messageKeys.length ≤ 2000 ∧
        r1.receiverChains.length ≤ 5 ∧
        (∀ rc' ∈ r1.receiverChains, ∀ mk ∈ rc'.messageKeys, mk.seed.length = 32) ∧
        r1.maxForwardJumps = 25000 ∧
        (∀ len2 : ℕ, len2 = r1.receiverChains.length →
          let idx0 := g.session.receiverChains.findIdx? (·.senderRatchetKey == their)
          let (t0, epochs0, cur0) := match idx0 with
            | some i => (g.chainEpochs.getD i 0, g.chainEpochs, g.epoch)
            | none => (g.epoch + 1, g.chainEpochs ++ [g.epoch + 1], g.epoch + 1)
          cur' = cur0 ∧ tOut = t0 ∧ cEps' = epochs0.drop (epochs0.length - len2)) := by
  intro their rc r0
  have hrc5 := hg.receiverChains_le_five
  have hsplit := ghostSplitEval_eq_of_le (ℓ := ℓ) hrc5
  unfold RatchetState.ensureReceiverChain
  rw [mut_exec_get_bind, mut_exec_liftE_bind]
  dsimp only [RatchetState.findReceiverChainKey, r0, RatchetState.findReceiverChainIndex]
  let ρ1 : Env (.prod ghostPartsT (.prod PK BV256) :: Γ) :=
    Env.cons (partsE.eval ρ, (their, rc)) ρ
  have hfind := eval_findChainWithIdx5E
    (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    (gpRcs (.fst .v0)) (.fst (.snd .v0)) ρ1
    (by simp [ρ1, gpRcs, Expr.eval, Expr.v0, Env.get, hparts, hsplit, hrc5])
  simp only [ρ1, gpRcs, Expr.eval, Expr.v0, Env.get, hparts, hsplit, List.findIdx?_map,
    Function.comp_def, encodeRecvChain] at hfind
  set lhs := (drRecvChainSetupE partsE theirE rcCoinsE).eval ρ with hlhs
  simp only [drRecvChainSetupE, Expr.eval, hparts, hsplit] at hlhs
  cases hidx0 : g.session.receiverChains.findIdx? (fun c => c.senderRatchetKey == their) with
  | some i =>
    rw [hidx0] at hfind
    obtain ⟨hi, hsrkBool, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx0
    let rcAct := g.session.receiverChains[i]
    have hgetAct : g.session.receiverChains[i]? = some rcAct := List.getElem?_eq_getElem hi
    have hsrk : rcAct.senderRatchetKey = their := beq_iff_eq.mp hsrkBool
    simp only [List.getElem?_map, hgetAct, Option.map_some] at hfind
    dsimp only
    rw [hgetAct]
    dsimp only
    dsimp only [gpRcs, Expr.v0, their, rc] at hfind hlhs
    rw [hfind] at hlhs
    simp only [Expr.eval, Env.get] at hlhs
    rcases hck : rcAct.chainKey with _ | ck
    · simp only [encodeRecvChain, hck, Option.map_none] at hlhs
      exact hlhs
    · simp only [encodeRecvChain, encodeChainKey, hck, Option.map_some] at hlhs
      rw [eval_getDZero5E _ _ _ (by
        simp [gpCEps, Expr.eval, Expr.v3, Env.get, hg.aligned, hrc5])] at hlhs
      simp only [gpRk, gpPrevCtr, gpSc, gpEp, gpCEps, Expr.eval, Expr.v2, Expr.v3,
        Env.get] at hlhs
      refine ⟨i, rcAct, g.epoch, g.chainEpochs.getD i 0, g.chainEpochs, hlhs,
        hidx0, hgetAct, hsrk, hck,
        hg.messageKeys_le_2000 rcAct (List.mem_of_getElem? hgetAct), hrc5,
        hg.messageKeySeed_eq, rfl, ?_⟩
      intro len2 hlen2
      simp [hlen2, hg.aligned]
  | none =>
    rw [hidx0] at hfind
    dsimp only [ρ1, hparts, hsplit, their, rc] at hfind
    have hv0 :
        (findChainWithIdx5E (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (gpRcs (.fst .v0)) (.fst (.snd .v0))).eval
          (Env.cons (t := .prod ghostPartsT (.prod PK BV256))
            ((partyToBool g.party, _), (theirE.eval ρ, rcCoinsE.eval ρ)) ρ) = (_, none) :=
      Prod.ext rfl hfind
    dsimp only [gpRcs, Expr.v0] at hv0 hlhs
    rw [hv0] at hlhs
    dsimp only at hlhs ⊢
    simp only [drRecvDhStepE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
      gpSc, gpRk, gpRcs, gpEp, gpCEps] at hlhs
    unfold RatchetState.dhRatchetStep
    rw [mut_exec_get_bind]
    dsimp only
    rcases hsc : g.session.senderChain with _ | sc
    · rw [hsc] at hlhs
      exact hlhs
    · rw [hsc] at hlhs
      dsimp +zetaHave only
      have htrk :
          RatchetState.takeRootKey.exec
            ⟨g.session.rootKey, some sc, g.session.receiverChains,
             g.session.previousCounter, maxForwardJumps⟩ =
          (.ok g.session.rootKey,
           ⟨0, some sc, g.session.receiverChains,
            g.session.previousCounter, maxForwardJumps⟩) := rfl
      rw [mut_exec_bind_m, htrk]
      dsimp only
      rw [mut_exec_liftE_bind]
      simp only [Option.map_some, eval_e2eCryptoOp, e2eCryptoOp_eval_sessionRootCreateChain,
        e2eCryptoOp_eval_sessionKeyPairGen, Expr.eval, Env.get,
        encodeSenderChain, privateKey_roundtrip] at hlhs
      rcases hrc1 : rootCreateChain C g.session.rootKey their sc.ratchetKey.privateKey with
        _ | ⟨rk1, rck⟩
      · rw [hrc1] at hlhs
        exact hlhs
      · rw [hrc1] at hlhs
        dsimp +zetaHave only at hlhs ⊢
        rw [mut_exec_liftE_bind]
        rcases hrc2 : rootCreateChain C rk1 their (KeyPair.generate C rc).privateKey with
          _ | ⟨rk2, sck⟩
        · rw [hrc2] at hlhs
          exact hlhs
        · rw [hrc2] at hlhs
          dsimp +zetaHave only at hlhs ⊢
          have hrck0 := rootCreateChain_index_zero C g.session.rootKey their
            sc.ratchetKey.privateKey hrc1
          have hsck0 := rootCreateChain_index_zero C rk1 their
            (KeyPair.generate C rc).privateKey hrc2
          let rcNew : ReceiverChain := ⟨their, some rck, []⟩
          let rcs1 := RatchetState.evictReceiverChains (g.session.receiverChains ++ [rcNew])
          obtain ⟨chainIdx, hfind1, hget1⟩ :=
            findIdx?_evict_pushed g.session.receiverChains their rck hrc5 hidx0
          rw [eval_pushEvict5E _ _ _ (by simp [Expr.eval, Env.get, hrc5]),
            eval_pushEvict5E _ _ _ (by simp [Expr.eval, Env.get, hg.aligned, hrc5])] at hlhs
          simp only [Expr.eval, Env.get, eval_e2ePureOp, e2ePureOp_eval_u32Lit,
            e2ePureOp_eval_u32Eq, e2ePureOp_eval_u32Sub, beq_iff_eq,
            List.length_map] at hlhs
          have hrcs1_len : rcs1.length ≤ 5 := by
            simp only [rcs1, RatchetState.evictReceiverChains, maxReceiverChains,
              List.length_drop, List.length_append, List.length_singleton]
            omega
          have hrcs1_seed : ∀ rc' ∈ rcs1, ∀ mk ∈ rc'.messageKeys, mk.seed.length = 32 := by
            intro rc' hrc' mk hmk
            rcases List.mem_append.mp (List.mem_of_mem_drop hrc') with h_old | h_new
            · exact hg.messageKeySeed_eq rc' h_old mk hmk
            · simp only [List.mem_singleton] at h_new
              subst h_new
              nomatch hmk
          refine ⟨chainIdx, rcNew, g.epoch + 1, g.epoch + 1,
            (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - 5),
            ?_, hfind1, hget1, rfl, rfl, by simp [rcNew], hrcs1_len, hrcs1_seed, rfl, ?_⟩
          · rw [hlhs, hrck0, hsck0]
            simp [their, rc, rcNew, RatchetState.evictReceiverChains, maxReceiverChains,
              List.map_drop, List.map_append, encodeSenderChain, encodeRecvChain, encodeChainKey]
          · intro len2 hlen2
            simp only [RatchetState.evictReceiverChains, maxReceiverChains, List.length_drop,
              List.length_append, List.length_singleton] at hlen2
            refine ⟨rfl, rfl, congrArg (List.drop · _) ?_⟩
            simp only [List.length_append, List.length_singleton, hlen2, hg.aligned]
            omega

private theorem drRecvConsumeC_eval {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {Γ : List (Ty S)}
    (theirE : Expr OO Γ PK) (msgCtrE : Expr OO Γ U32)
    (rcs1E : Expr OO Γ (.list drRecvChainT)) (activeE : Expr OO Γ (drChainActiveT ℓ))
    (ρ : Env Γ) {r1 : RatchetState} {ck : ChainKey} {chainIdx : ℕ} {rcAct : ReceiverChain}
    (hrcs1 : rcs1E.eval ρ = r1.receiverChains.map (encodeRecvChain (ℓ := ℓ)))
    (hact : activeE.eval ρ = ((ck.key, ck.index), rcAct.messageKeys.map encodeMsgKey))
    (hfind : r1.findReceiverChainIndex (theirE.eval ρ) = some chainIdx)
    (hget : r1.receiverChains[chainIdx]? = some rcAct)
    (hsrk : rcAct.senderRatchetKey = theirE.eval ρ)
    (hck : rcAct.chainKey = some ck)
    (hmk_le : rcAct.messageKeys.length ≤ 2000)
    (hr1_le : r1.receiverChains.length ≤ 5)
    (hr1_seed : ∀ rc' ∈ r1.receiverChains, ∀ mk ∈ rc'.messageKeys, mk.seed.length = 32)
    (hmfj : r1.maxForwardJumps = 25000) :
    match (RatchetState.consumeMessageKey C.F (theirE.eval ρ) ck (msgCtrE.eval ρ) .whisper).exec r1 with
    | (.error _, _) =>
      (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I theirE msgCtrE rcs1E activeE).eval ρ = pure none
    | (.ok mkg, r2) =>
      (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I theirE msgCtrE rcs1E activeE).eval ρ =
        pure (some (encodeMsgKey mkg, r2.receiverChains.map (encodeRecvChain (ℓ := ℓ)))) ∧
      mkg.seed.length = 32 ∧
      r2.receiverChains.length = r1.receiverChains.length ∧
      (∀ rc' ∈ r2.receiverChains, ∀ mk ∈ rc'.messageKeys, mk.seed.length = 32) ∧
      r2.rootKey = r1.rootKey ∧
      r2.previousCounter = r1.previousCounter ∧
      r2.senderChain = r1.senderChain := by
  set their := theirE.eval ρ with htheir_def
  set ctr := msgCtrE.eval ρ with hctr_def
  have hact_seed : ∀ mk ∈ rcAct.messageKeys, mk.seed.length = 32 :=
    hr1_seed rcAct (List.mem_of_getElem? hget)
  have hfind_enc :
      (r1.receiverChains.map (encodeRecvChain (ℓ := ℓ))).findIdx?
        (fun c => c.1 == their) = some chainIdx := by
    rw [List.findIdx?_map]
    exact hfind
  set lhs := (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    I theirE msgCtrE rcs1E activeE).eval ρ with hlhs
  unfold RatchetState.consumeMessageKey
  simp only [drRecvConsumeC, Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind,
    eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32ToNat, e2ePureOp_eval_u32Sub,
    ← htheir_def, ← hctr_def, hrcs1, hact,
    decide_eq_true_eq] at hlhs
  by_cases hlt : ctr < ck.index
  · simp only [hlt, ↓reduceIte] at hlhs ⊢
    rw [mut_exec_bind_m]
    unfold RatchetState.takeSkippedKey
    rw [mut_exec_get_bind, hfind]
    dsimp only
    rw [hget]
    dsimp only
    simp only [drRecvTakeSkippedE, Expr.eval, Expr.v0, Env.get] at hlhs
    let topV : ((PK.denote × U32.denote) ×
        (List (drRecvChainT (ℓ := ℓ)).denote × (drChainActiveT ℓ).denote)) :=
      ((their, ctr), (r1.receiverChains.map (encodeRecvChain (ℓ := ℓ)),
        ((ck.key, ck.index), rcAct.messageKeys.map encodeMsgKey)))
    have hts := eval_takeSkippedFromListE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.snd (.snd (.snd .v0))) (.snd (.fst .v0))
      (Env.cons (t := .prod (.prod PK U32) (.prod (.list drRecvChainT) (drChainActiveT ℓ))) topV
        (Env.cons (t := .prod (.prod PK U32) (.prod (.list drRecvChainT) (drChainActiveT ℓ))) topV ρ))
      (by simp [topV, Expr.eval, Expr.v0, Env.get, hmk_le])
    simp only [topV, Expr.eval, Expr.v0, Env.get, List.findIdx?_map, Function.comp_def,
      encodeMsgKey] at hts
    cases hpos : rcAct.messageKeys.findIdx? (fun mk => mk.counter == ctr) with
    | none =>
      rw [hpos] at hts
      rw [hts] at hlhs
      exact hlhs
    | some pos =>
      obtain ⟨hpos_lt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hpos
      let key := rcAct.messageKeys[pos]
      have hkey_get : rcAct.messageKeys[pos]? = some key := List.getElem?_eq_getElem hpos_lt
      rw [hpos] at hts
      rw [hts] at hlhs
      dsimp only
      rw [hkey_get]
      simp only [List.getElem?_map, hkey_get, Option.map_some] at hlhs
      dsimp only at hlhs ⊢
      rw [eval_replaceFirstChain5E _ _ _ _
        (by simp [Expr.eval, Expr.v2, Env.get, hr1_le])
        (by simpa [Expr.eval, Expr.v2, Env.get] using hfind_enc)] at hlhs
      simp only [Expr.eval, Expr.v1, Expr.v2, Env.get] at hlhs
      let rcUpd : ReceiverChain := { rcAct with messageKeys := rcAct.messageKeys.eraseIdx pos }
      have hnew_enc :
          (their, (some (ck.key, ck.index), (rcAct.messageKeys.map encodeMsgKey).eraseIdx pos)) =
            encodeRecvChain (ℓ := ℓ) rcUpd := by
        dsimp only [rcUpd, encodeRecvChain, encodeChainKey]
        rw [List.eraseIdx_map, ← hsrk, hck]
        rfl
      rw [hnew_enc, ← List.map_set] at hlhs
      refine ⟨hlhs, hact_seed key (List.mem_of_getElem? hkey_get), List.length_set, ?_, rfl, rfl, rfl⟩
      intro rc' hrc' mk hmk
      rcases List.mem_or_eq_of_mem_set hrc' with h_old | rfl
      · exact hr1_seed rc' h_old mk hmk
      · exact hact_seed mk (List.mem_of_mem_eraseIdx hmk)
  · simp only [hlt, ↓reduceIte] at hlhs ⊢
    rw [mut_exec_get_bind]
    simp only [hmfj]
    by_cases hj : 25000 < (ctr - ck.index).toNat
    · simp only [hj, ↓reduceIte] at hlhs ⊢
      exact hlhs
    · simp only [hj, ↓reduceIte] at hlhs ⊢
      have hle_ck : ck.index ≤ ctr := BitVec.not_lt.mp hlt
      rw [advanceSingleChainC_eval_iterate] at hlhs
      simp only [Expr.eval, Env.get] at hlhs
      rw [chainAdvStepFn_iterate_eq_advanceChain C.F their ctr (ctr - ck.index).toNat 25000 ck r1
          chainIdx rcAct hle_ck (BitVec.toNat_sub_of_le hle_ck).symm (Nat.le_of_not_lt hj)
          hfind hget hmk_le,
        pure_bind] at hlhs
      rw [mut_exec_bind_m]
      rcases hadv_ex : (RatchetState.advanceChain C.F their ctr (ctr - ck.index).toNat ck).exec r1 with
        ⟨err | ⟨ckKey, ckIdx⟩, rOut⟩
      · rw [hadv_ex] at hlhs
        exact hlhs
      · rw [hadv_ex] at hlhs
        dsimp only at hlhs ⊢
        rw [mut_exec_liftE_bind]
        obtain ⟨rcOut, hfOut, hgOut, hsrkOut, hseedOut, hrOut_eq⟩ :=
          advanceChain_preserves_slot C.F their ctr (ctr - ck.index).toNat ck r1 chainIdx rcAct
            hfind hget hsrk hmk_le hact_seed hadv_ex
        rw [hgOut] at hlhs
        simp only [drRecvAfterAdvE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
          eval_e2eCryptoOp, e2eCryptoOp_eval_chainStep] at hlhs
        rcases hnext : (⟨ckKey, ckIdx⟩ : ChainKey).nextChainKey C.F with _ | ckNext
        · rw [hnext] at hlhs
          exact hlhs
        · rw [hnext] at hlhs
          dsimp only at hlhs ⊢
          rw [mut_exec_bind_m]
          have hset_exec :
              (RatchetState.setReceiverChainKey their ckNext).exec rOut =
                (.ok (),
                 { rOut with receiverChains :=
                     rOut.receiverChains.set chainIdx { rcOut with chainKey := some ckNext } }) := by
            unfold RatchetState.setReceiverChainKey
            rw [mut_exec_get_bind, hfOut]
            dsimp only
            rw [hgOut]
            rfl
          rw [hset_exec]
          dsimp only
          let rcFinal : ReceiverChain := { rcOut with chainKey := some ckNext }
          have hr2_rcs :
              rOut.receiverChains.set chainIdx rcFinal =
                r1.receiverChains.set chainIdx rcFinal := by
            rw [hrOut_eq]
            exact List.set_set rcOut
          rw [eval_replaceFirstChain5E _ _ _ _
            (by simp [Expr.eval, Env.get, hr1_le])
            (by simpa [Expr.eval, Expr.v1, Env.get] using hfind_enc)] at hlhs
          simp only [Expr.eval, Env.get] at hlhs
          have hfinal_enc :
              (their, (some (ckNext.key, ckNext.index), rcOut.messageKeys.map encodeMsgKey)) =
                encodeRecvChain (ℓ := ℓ) rcFinal := by
            simp [rcFinal, encodeRecvChain, encodeChainKey, ← hsrkOut]
          rw [hfinal_enc, ← List.map_set, ← hr2_rcs] at hlhs
          refine ⟨hlhs, chainKey_messageKeys_seed_len C.F ⟨ckKey, ckIdx⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hr2_rcs, List.length_set]
          · intro rc' hrc' mk hmk
            rw [hr2_rcs] at hrc'
            rcases List.mem_or_eq_of_mem_set hrc' with h_old | rfl
            · exact hr1_seed rc' h_old mk hmk
            · exact hseedOut mk hmk
          · rw [hrOut_eq]
          · rw [hrOut_eq]
          · rw [hrOut_eq]

theorem drReceiveC_eval_core (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256))) (ρ : Env Γ)
    (idA idB : IdentityKey)
    (hg : PartyReachInv C K (e.eval ρ).1) :
    (drReceiveC hooks I e).eval ρ =
      pure (
        let (g, (c, rc)) := e.eval ρ
        let prm := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
        match SignalMessage.tryFrom prm.codec c with
        | .error _ => none
        | .ok msg =>
          if g.session.version.toNat ≠ msg.messageVersion.toNat then none
          else
            match TripleRatchet.fromSessionState.exec g.session with
            | (.error _, _) => none
            | (.ok tr0, s1) =>
              match (RatchetState.ensureReceiverChain prm.C msg.senderRatchetKey rc).exec
                  tr0.ratchet with
              | (.error _, _) => none
              | (.ok ck, r1) =>
                match (RatchetState.consumeMessageKey prm.C.F msg.senderRatchetKey ck msg.counter
                    .whisper).exec r1 with
                | (.error _, _) => none
                | (.ok mkg, r2) =>
                  if prm.spqr.recvPanics tr0.pqrState msg.pqRatchet then none
                  else
                    match prm.spqr.recv tr0.pqrState msg.pqRatchet with
                    | .error _ => none
                    | .ok (newPq, pqKey) =>
                      let mks := mkg.generateKeys prm.C.F pqKey
                      if !(msg.verifyMacWithAddresses prm.C.F (prm.expectedAddrs g.party)
                            tr0.remoteIdentityKey tr0.localIdentityKey mks.macKey) then
                        none
                      else
                        match (e2eCryptoOps ℓ P C K).eval .aes256CbcDec
                            (mks.cipherKey, (mks.iv, msg.ciphertext)) with
                        | none => none
                        | some pt =>
                          let tr1 : TripleRatchet Bytes := { tr0 with ratchet := r2, pqrState := newPq }
                          let s' := (tr1.applyToSessionState s1).clearUnacknowledgedPreKeyMessage
                          let idx0 := g.session.receiverChains.findIdx?
                            (·.senderRatchetKey == msg.senderRatchetKey)
                          let (t, epochs, cur) := match idx0 with
                            | some i => (g.chainEpochs.getD i 0, g.chainEpochs, g.epoch)
                            | none => (g.epoch + 1, g.chainEpochs ++ [g.epoch + 1], g.epoch + 1)
                          let epochs := epochs.drop (epochs.length - s'.receiverChains.length)
                          some ({ g with session := s', epoch := cur, chainEpochs := epochs },
                            (t, (msg.counter.toNat + 1, pt)))) := by
  rcases he : e.eval ρ with ⟨g, ⟨c, rc⟩⟩
  rw [he] at hg
  dsimp only at hg
  have hparse : E2EPureOp.eval ℓ .signalMsgParse c = _ := e2ePureOps_eval_signalMsgParse_lossless ℓ c
  have hsplit := ghostSplitEval_eq_of_le (ℓ := ℓ) hg.receiverChains_le_five
  have hsplitOp : E2EPureOp.eval ℓ .ghostStateSplit g = _ := hsplit
  simp only [drReceiveC, Comp.eval, Expr.eval, pure_bind, he]
  change _ =
    pure (match SignalMessage.tryFrom protoSignalCodec c with
      | .error _ => none
      | .ok msg => _)
  have hpre :
      (drRecvPreE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.fst .v0) (.fst (.snd .v0))).eval
        (Env.cons (t := .prod GhostStT (.prod (B 32) BV256)) (g, (c, rc)) ρ) =
      match SignalMessage.tryFrom protoSignalCodec c with
      | .error _ => none
      | .ok msg =>
        if g.session.version.toNat ≠ msg.messageVersion.toNat then none
        else
          match g.session.remoteIdentity with
          | none => none
          | some rem =>
            some (ghostSplitEval (ℓ := ℓ) g,
              (rem, (msg.senderRatchetKey, (msg.counter, (msg.ciphertext, msg.pqRatchet))))) := by
    simp only [drRecvPreE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, eval_e2ePureOp]
    rw [hparse]
    rcases SignalMessage.tryFrom protoSignalCodec c with _ | msg
    · rfl
    · dsimp only
      rw [hsplitOp, hsplit]
      simp only [gpVer, gpRemId, SessionState.version, eval_sessionVersionEffE,
        e2ePureOp_eval_u32ToNat, e2ePureOp_eval_u8ToNat,
        Expr.eval, Env.get, decide_eq_true_eq, ne_eq]
      by_cases hv :
          (if g.session.sessionVersion = 0 then (2 : BitVec 32)
           else g.session.sessionVersion).toNat = msg.messageVersion.toNat
      · simp only [hv, not_true_eq_false, ↓reduceIte]
        cases g.session.remoteIdentity with
        | none => rfl
        | some _ => rfl
      · simp only [hv, not_false_eq_true, ↓reduceIte]
  rw [hpre]
  simp only [Expr.eval, Expr.v0, Env.get]
  rcases htry : SignalMessage.tryFrom protoSignalCodec c with _ | msg
  · rfl
  · dsimp only
    by_cases hver : g.session.version.toNat = msg.messageVersion.toNat
    · simp only [hver, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [tripleFromSessionState_exec]
      rcases hrem : g.session.remoteIdentity with _ | remId
      · rfl
      · dsimp only
        rw [show (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).C = C from rfl,
          show (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).spqr =
            spqrV1SessionUniformCoins C.F K from rfl]
        let ρPre := Env.cons (t := .prod ghostPartsT (.prod IdKey (drRecvMsgT ℓ)))
          (ghostSplitEval (ℓ := ℓ) g,
            (remId, (msg.senderRatchetKey, (msg.counter, (msg.ciphertext, msg.pqRatchet)))))
          (Env.cons (t := .prod GhostStT (.prod (B 32) BV256)) (g, (c, rc)) ρ)
        have hsetup := eval_drRecvChainSetupE
          (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1)) ρPre hg rfl
        dsimp only [ρPre, Expr.eval, Expr.v0, Expr.v1] at hsetup
        simp only [Env.get] at hsetup
        dsimp only [Expr.v1]
        rcases hens : (RatchetState.ensureReceiverChain C msg.senderRatchetKey rc).exec
            ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
             g.session.previousCounter, maxForwardJumps⟩ with ⟨_ | ck, r1⟩
        · rw [hens] at hsetup
          rw [hsetup]
        · rw [hens] at hsetup
          obtain ⟨chainIdx, rcAct, cur', tOut, cEps', hset_eq, hfind1, hget1, hsrk1, hck1,
            hmk1_le, hr1_le, hr1_seed, hmfj1, hepochs⟩ := hsetup
          rw [hset_eq]
          dsimp only [Expr.v1]
          let ρSetup := Env.cons (t := .prod (drRatchetMidT ℓ) (drChainActiveT ℓ))
            ((r1.rootKey,
              (r1.previousCounter,
               (r1.senderChain.map (encodeSenderChain (ℓ := ℓ)),
                (r1.receiverChains.map (encodeRecvChain (ℓ := ℓ)),
                 (cur', (tOut, cEps')))))),
             ((ck.key, ck.index), rcAct.messageKeys.map encodeMsgKey)) ρPre
          have hcons := drRecvConsumeC_eval
            (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I
            (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
            (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0) ρSetup
            rfl rfl hfind1 hget1 hsrk1 hck1 hmk1_le hr1_le hr1_seed hmfj1
          dsimp only [ρSetup, ρPre, Expr.eval, Expr.v0, Expr.v1] at hcons
          simp only [Env.get] at hcons
          rcases hcmk :
              (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter .whisper).exec
                r1 with ⟨_ | mkg, r2⟩
          · rw [hcmk] at hcons
            rw [hcons, pure_bind]
          · rw [hcmk] at hcons
            obtain ⟨hcons_eq, hmkg_seed, hr2_len, hr2_seed, hr2_rk, hr2_pc, hr2_sc⟩ := hcons
            rw [hcons_eq, pure_bind]
            let ρCons := Env.cons (t := .prod (.prod BV256 U32) (.list drRecvChainT))
              (encodeMsgKey mkg, r2.receiverChains.map (encodeRecvChain (ℓ := ℓ)))
              (Env.cons (t := drRecvConsumeOutT ℓ)
                (some (encodeMsgKey mkg, r2.receiverChains.map (encodeRecvChain (ℓ := ℓ))))
                ρSetup)
            have hpq := hooks.recvC_eval I
              (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3)))))) ρCons
              (by simp [ρCons, ρSetup, ρPre, gpPqSt, Expr.eval, Expr.v3, Env.get, hsplit, hg.topTight])
            simp only [ρCons, ρSetup, ρPre, gpPqSt, Expr.eval, Expr.v3, Env.get] at hpq
            conv_rhs at hpq => simp only [hsplit]
            dsimp only [gpPqSt, Expr.v3]
            rw [hpq]
            by_cases hpan :
                (spqrV1SessionUniformCoins C.F K).recvPanics g.session.pqRatchetState msg.pqRatchet
            · simp [hpan, pure_bind]
            · simp only [Bool.eq_false_iff.mpr hpan, Bool.false_eq_true, ↓reduceIte]
              rcases (spqrV1SessionUniformCoins C.F K).recv g.session.pqRatchetState msg.pqRatchet with
                _ | ⟨newPq, pqKey⟩
              · simp [pure_bind]
              · have haddr :
                    (expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
                      (.bool (partyToBool g.party))).eval Env.nil =
                      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).expectedAddrs
                        g.party := by
                  rw [eval_expectedAddrsE]
                  simp only [Expr.eval, boolToParty_partyToBool_eq]
                  cases g.party with
                  | A => rfl
                  | B => rfl
                rw [eval_expectedAddrsE] at haddr
                simp only [Expr.eval, boolToParty_partyToBool_eq] at haddr
                simp only [pure_bind, drRecvFinishE, eval_expectedAddrsE, gpIsB, gpVer, gpLocId,
                  gpRemId, gpMk, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, eval_e2ePureOp,
                  eval_e2eCryptoOp, e2ePureOp_eval_ghostStateJoin, e2ePureOp_eval_u32ToNat,
                  e2eCryptoOp_eval_deriveMsgKeys, e2eCryptoOp_eval_signalMsgVerifyMac,
                  e2eCryptoOp_eval_aes256CbcDec, hsplit, htry,
                  boolToParty_partyToBool_eq, haddr]
                rw [salt_roundtrip pqKey,
                  show (⟨keyToBytes32 (encodeMsgKey mkg).1, (encodeMsgKey mkg).2⟩ :
                      MessageKeyGenerator) = mkg from
                    decodeMsgKey_encodeMsgKey hmkg_seed]
                have hsc_dec :
                    (r1.senderChain.map (encodeSenderChain (ℓ := ℓ))).map decodeSenderChain =
                      r2.senderChain := by
                  rw [hr2_sc]
                  cases r1.senderChain with
                  | none => rfl
                  | some _ => simp [decodeSenderChain_encodeSenderChain]
                obtain ⟨hcur, htOut, hcEps⟩ := hepochs r2.receiverChains.length hr2_len
                cases msg.verifyMacWithAddresses C.F
                    ((paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).expectedAddrs
                      g.party)
                    remId g.session.localIdentity (mkg.generateKeys C.F pqKey).macKey with
                | false => simp
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rcases aesCbcDecrypt C.D (mkg.generateKeys C.F pqKey).cipherKey
                      (mkg.generateKeys C.F pqKey).iv msg.ciphertext with _ | pt
                  · rfl
                  · refine congrArg pure (congrArg some ?_)
                    rw [ghostJoinEval_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _
                        (by simpa [hr2_len] using hr1_le),
                      boolToParty_partyToBool_eq,
                      decodeRecvChains_encodeRecvChains r2.receiverChains hr2_seed,
                      hsc_dec, ← hr2_rk, ← hr2_pc, hrem, hcur, htOut, hcEps]
                    rfl
    · simp only [hver, ne_eq, not_false_eq_true, ↓reduceIte]

theorem drReceiveC_eval_params (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256))) (ρ : Env Γ)
    (idA idB : IdentityKey)
    (hg : PartyReachInv C K (e.eval ρ).1) :
    (drReceiveC hooks I e).eval ρ =
      pure (
        ((paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).receive
            (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2).map
          fun (g', t, idx, ptBytes) => (g', (t, (idx, padOrTruncatePlain ℓ ptBytes)))) := by
  rw [drReceiveC_eval_core hooks I e ρ idA idB hg]
  congr 1
  rcases e.eval ρ with ⟨g, ⟨c, rc⟩⟩
  dsimp only
  set prm := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  have hprmD : prm.C.D = C.D := rfl
  dsimp only [CryptoGames.LibsignalSession.Params.receive, SessionState.tryDecryptFromRecord]
  rcases SignalMessage.tryFrom prm.codec c with _ | msg
  · rfl
  · dsimp only [Option.map]
    by_cases hver : g.session.version.toNat = msg.messageVersion.toNat
    · simp only [hver, ne_eq, not_true_eq_false, ↓reduceIte]
      unfold SessionState.tryDecryptWithState
      rw [mut_exec_bind_m]
      rcases TripleRatchet.fromSessionState.exec g.session with ⟨_ | tr0, s1⟩
      · rfl
      · dsimp only
        rw [mut_exec_bind_m]
        unfold TripleRatchet.decrypt TripleRatchet.onRatchet
        rw [mut_exec_bind_m, mut_exec_zoom_m]
        rcases (RatchetState.ensureReceiverChain prm.C msg.senderRatchetKey rc).exec tr0.ratchet with
          ⟨_ | ck, r1⟩
        · rfl
        · dsimp only
          rw [mut_exec_bind_m, mut_exec_zoom_m]
          rcases (RatchetState.consumeMessageKey prm.C.F msg.senderRatchetKey ck msg.counter
              .whisper).exec r1 with ⟨_ | mkg, r2⟩
          · rfl
          · dsimp only
            rw [mut_exec_get_bind]
            by_cases hpan : prm.spqr.recvPanics tr0.pqrState msg.pqRatchet
            · simp only [hpan, ↓reduceIte]
              rfl
            · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
              rcases prm.spqr.recv tr0.pqrState msg.pqRatchet with (_ | _) | ⟨newPq, pqKey⟩
              · rfl
              · rfl
              · dsimp only
                rw [mut_exec_pure_bind]
                by_cases hmac :
                    !(msg.verifyMacWithAddresses prm.C.F (prm.expectedAddrs g.party)
                        tr0.remoteIdentityKey tr0.localIdentityKey
                        (mkg.generateKeys prm.C.F pqKey).macKey)
                · simp only [hmac, ↓reduceIte]
                  rfl
                · simp only [hmac, Bool.false_eq_true, ↓reduceIte, e2eCryptoOp_eval_aes256CbcDec]
                  rw [← hprmD]
                  rcases aesCbcDecrypt prm.C.D (mkg.generateKeys prm.C.F pqKey).cipherKey
                      (mkg.generateKeys prm.C.F pqKey).iv msg.ciphertext with _ | ptBytes
                  · rfl
                  · dsimp only [liftE]
                    rw [mut_exec_bind_m]
                    rfl
    · simp only [hver, ne_eq, not_false_eq_true, ↓reduceIte]

/-- `Comp.eval` agreement of `drReceiveC` with `sessionSchemeFixedSpk.receive` under `PartyReachInv`. -/
theorem drReceiveC_eval (hooks : SpqrDslHooks ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface S T) {Γ : List (Ty S)}
    (e : Expr OO Γ (.prod GhostStT (.prod (B 32) BV256))) (ρ : Env Γ)
    (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (hg : PartyReachInv C K (e.eval ρ).1) :
    (drReceiveC hooks I e).eval ρ =
      pure ((sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).receive
        (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2) := by
  rw [drReceiveC_eval_params hooks I e ρ idA idB hg]
  rfl

end RecvProgram

end Computational.Proofs.E2E.Dsl.DrSessionSimRecv
