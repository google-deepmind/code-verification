/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscVals

/-!
# Real-Primitive & Real-SPQR `¬ BobStartCollision` at Split 81 (`Call 6`)
-/

public section
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81

open scoped DY.Libsignal.Composed

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk kdfRk maxForwardJumps
   parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BobStartCollision Compat Ghost Move OpaqueSymbolSemantics PreKeyFields ProtocolSetup bobChain
   bobKeys bobTerms gamma gamma' honestSalts parsePreKeyWire plaintextTerms prefixTerms randTerm
   runTraceMoves runVis setupPublic setupSecret spqrIdx spqrKeyBytes)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberE1 compKyberE2 compKyberPk compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs (x81Idx1)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobSt81)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wireAt wireAt40_eq_fast wireAt40_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 (sendAt80_eq_fast sendAt80_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81 (Split81RealWitness)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)

@[expose] def newVals81 : List Val :=
  [vEk2Pk, vCt2, vEncOut1 innerWire81Fast] ++ vBobTerms81

@[expose] def baseVals81 : List Val :=
  [vEk1Pk, vCt1, vEncOut1 innerWire81Fast, vEncOut2, vEk2Pk, vCt2, vEncOut5,
   vPt1, vPt2, vPt5] ++ vSecrets4

@[expose] def newCs81 : List CandEntry :=
  dedupCands (newVals81.flatMap Prod.snd)

@[expose] def proxyCs81 : List CandEntry :=
  (baseVals81.flatMap Prod.snd) ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1Cks vSid1 1
    vSpqrSt0_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1'Cks vSid1 1
    vSpqrSt1_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1''Cks vSid1 1
    vSpqrSt2_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2Cks vSid2 1
    vSpqrSt0_s2 vSpkBPk vCk2 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2'Cks vSid2 1
    vSpqrSt1_s2 vSpkBPk vCk2 1 ++
  singleRecvTrStateCands false true vSerIkB vSerIkA vBobRk2 vDhsBob vBobCks vSid1 2
    vSpqrBob1_s1 vDhs1Pk vStA1''Cks 2

@[expose] def anchorSfxs81 : List HwBytes :=
  singleRecvAnchorSfxs 1 vCk1.1 ++
  singleRecvAnchorSfxs 1 vCk2.1 ++
  singleRecvAnchorSfxs 2 vStA1''Cks.1

private def bsc81FastBool : Bool :=
  let ikA := vIkA
  let ikB := vIkB
  let spkB := vSpkB
  let pqsk := vPqsk
  withVal (vDhPkKnown 5 ikA ikAPkCert) fun ikAPk =>
  withVal (vDhPkKnown 6 ikB ikBPkCert) fun ikBPk =>
  withVal (vDhPkKnown 7 spkB spkBPkCert) fun spkBPk =>
  withVal (vKemPk pqsk compKyberPk) fun pqpk =>
  withVal (vSerializedIk ikAPk) fun serIkA =>
  withVal (vSerializedIk ikBPk) fun serIkB =>
  withSecrets4 ikA ikB spkB pqsk fun sec4 =>
  let ek1Sk := vEk1Sk
  withVal (vDhPkKnown 11 ek1Sk ek1PkCert) fun ek1Pk =>
  let ent1 := vEnt1
  withVal (vKemEncapFstKnown 13 pqpk ent1 compKyberCt1) fun ct1 =>
  withHandshakeKeysKnown 14 ikA ikB spkB pqpk ek1Sk ent1
    ikAPkCert ikBPkCert spkBPkCert ek1PkCert dh1Cert dh2_s1Cert dh3_s1Cert compKyberSs1 hk1Cert
    5 6 7 11 8 fun rk1 ck1 pqr1 =>
  let dhs1 := vDhs1
  withVal (vDhPkKnown 22 dhs1 dhs1PkCert) fun dhs1Pk =>
  withVal (vAgreeDhPkKnown 23 22 7 dhs1 spkB dhs1PkCert spkBPkCert dhS1Cert) fun dhS1 =>
  withKdfRk 24 rk1 dhS1 chain1Cert fun stA1Rk stA1Cks =>
  withVal (vConcat dhs1Pk rk1) fun sid1 =>
  withKdfCk 27 28 stA1Cks step1Cert fun stA1'Cks seed1 =>
  withKdfCk 29 30 stA1'Cks step2Cert fun stA1''Cks seed2 =>
  withVal (vSpqrInitKnown pqr1 vSpqrA2B st0Cert_s1) fun spqrSt0_s1 =>
  withVal (vSpqrChainKeyKnown pqr1 vSpqrA2B vSpqrIdx1 ck1Cert_s1) fun salt1_s1 =>
  let pt1 := vPt1
  let coins1 := vCoins1
  withVal (vSpqrSendStateKnown spqrSt0_s1 coins1 st1Cert_s1) fun spqrSt1_s1 =>
  withVal (vSpqrSendMsgKnown spqrSt0_s1 coins1 pqMsg1Cert_s1) fun pqMsg1_s1 =>
  withTrMsgKeys 33 salt1_s1 seed1 mk1Cert fun mk1_ck mk1_mk mk1_iv =>
  withVal (vSymEncKnown 37 mk1_ck mk1_iv pt1 sym1Cert) fun sym1 =>
  withVal (vTrWireKnown dhs1Pk sym1 pqMsg1_s1 innerWire81Fast) fun wire1 =>
  withComputeMac 38 39 mk1_mk serIkA serIkB wire1 mac1HmacCert fun mac1 =>
  withVal (vConcat wire1 mac1) fun encOut1 =>
  let pt2 := vPt2
  withVal (st2Cert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun spqrSt2_s1 =>
  withVal (spqrKeyBytes salt2RawCert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun salt2_s1 =>
  withVal (pqMsg2Cert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun pqMsg2_s1 =>
  withTrMsgKeys 42 salt2_s1 seed2 mk2Cert fun mk2_ck mk2_mk mk2_iv =>
  withVal (vSymEncKnown 46 mk2_ck mk2_iv pt2 sym2Cert) fun sym2 =>
  withVal (vTrWireKnown dhs1Pk sym2 pqMsg2_s1 innerWire40Fast) fun wire2 =>
  withComputeMac 47 48 mk2_mk serIkA serIkB wire2 mac2HmacCert fun mac2 =>
  withVal (vConcat wire2 mac2) fun encOut2 =>
  let dhsBob := vDhsBob
  withVal (vAgreeDhPkKnown 64 63 22 dhsBob dhs1 dhsBobPkCert dhs1PkCert dhBobCert) fun dhBob =>
  withKdfRk 65 stA1Rk dhBob chainBobCert fun bobRk2 bobCks =>
  withVal (vSpqrInitKnown pqr1 vSpqrB2A st0BobCert_s1) fun spqrBob0_s1 =>
  withVal (vSpqrRecvStateKnown spqrBob0_s1 pqMsg2_s1 stBCert_s1) fun spqrBob1_s1 =>
  let ek2Sk := vEk2Sk
  withVal (vDhPkKnown 69 ek2Sk ek2PkCert) fun ek2Pk =>
  let ent2 := vEnt2
  withVal (vKemEncapFstKnown 71 pqpk ent2 compKyberCt2) fun ct2 =>
  withHandshakeKeysKnown 72 ikA ikB spkB pqpk ek2Sk ent2
    ikAPkCert ikBPkCert spkBPkCert ek2PkCert dh1Cert dh2_s2Cert dh3_s2Cert compKyberSs2 hk2Cert
    5 6 7 69 8 fun rk2 ck2 pqr2 =>
  let dhs2 := vDhs2
  withVal (vDhPkKnown 80 dhs2 dhs2PkCert) fun dhs2Pk =>
  withVal (vAgreeDhPkKnown 81 80 7 dhs2 spkB dhs2PkCert spkBPkCert dhS2Cert) fun dhS2 =>
  withKdfRk 82 rk2 dhS2 chain2Cert fun stA2Rk stA2Cks =>
  withVal (vConcat dhs2Pk rk2) fun sid2 =>
  withKdfCk 85 86 stA2Cks step5Cert fun stA2'Cks seed5 =>
  withVal (vSpqrInitKnown pqr2 vSpqrA2B st0Cert_s2) fun spqrSt0_s2 =>
  withVal (vSpqrChainKeyKnown pqr2 vSpqrA2B vSpqrIdx1 ck1Cert_s2) fun salt5_s2 =>
  let pt5 := vPt5
  let coins5 := vCoins5
  withVal (vSpqrSendStateKnown spqrSt0_s2 coins5 st1Cert_s2) fun spqrSt1_s2 =>
  withVal (vSpqrSendMsgKnown spqrSt0_s2 coins5 pqMsg1Cert_s2) fun pqMsg1_s2 =>
  withTrMsgKeys 89 salt5_s2 seed5 mk5Cert fun mk5_ck mk5_mk mk5_iv =>
  withVal (vSymEncKnown 93 mk5_ck mk5_iv pt5 sym5Cert) fun sym5 =>
  withVal (vTrWireKnown dhs2Pk sym5 pqMsg1_s2 innerWire80Fast) fun wire5 =>
  withComputeMac 94 95 mk5_mk serIkA serIkB wire5 mac5HmacCert fun mac5 =>
  withVal (vConcat wire5 mac5) fun encOut5 =>
  withKdfRk 96 rk2 dhS1 chain81Cert fun _ c81Ck =>
  withKdfCk 99 100 c81Ck step81Cert fun c81'Ck seed81 =>
  withTrialFour 101 vZeroKey seed81 serIkA serIkB wire1 trZ81Cert fun trZ =>
  withTrialFour 107 salt1_s1 seed81 serIkA serIkB wire1 trS1_81Cert fun trS1 =>
  withTrialFour 113 salt2_s1 seed81 serIkA serIkB wire1 trS2_81Cert fun trS2 =>
  withTrialFour 119 salt5_s2 seed81 serIkA serIkB wire1 trS5_81Cert fun trS5 =>
  let bobTerms :=
    [rk2, ck2, pqr2, c81Ck, c81'Ck, pt1] ++ trZ ++ trS1 ++ trS2 ++ trS5
  let newVals := [ek2Pk, ct2, encOut1] ++ bobTerms
  let baseVals :=
    [ek1Pk, ct1, encOut1, encOut2, ek2Pk, ct2, encOut5, pt1, pt2, pt5] ++ sec4
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1Cks sid1 1
    spqrSt0_s1 spkBPk ck1 1 fun stC1 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1'Cks sid1 1
    spqrSt1_s1 spkBPk ck1 1 fun stC2 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1''Cks sid1 1
    spqrSt2_s1 spkBPk ck1 1 fun stC3 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA2Rk dhs2 stA2Cks sid2 1
    spqrSt0_s2 spkBPk ck2 1 fun stC4 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA2Rk dhs2 stA2'Cks sid2 1
    spqrSt1_s2 spkBPk ck2 1 fun stC5 =>
  withSingleRecvTrStateCands false true serIkB serIkA bobRk2 dhsBob bobCks sid1 2
    spqrBob1_s1 dhs1Pk stA1''Cks 2 fun stC6 =>
  withDedupCands (newVals.flatMap Prod.snd) [] fun newCs =>
    noCandCollisionHsBool newCs
      ((baseVals.flatMap Prod.snd) ++ stC1 ++ stC2 ++ stC3 ++ stC4 ++ stC5 ++ stC6)
      (singleRecvAnchorSfxs 1 ck1.1 ++
       singleRecvAnchorSfxs 1 ck2.1 ++
       singleRecvAnchorSfxs 2 stA1''Cks.1)

private theorem bsc81FastBool_true : bsc81FastBool = true := by
  decide +kernel

section
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc noCandCollisionHsBool
  singleRecvTrStateCands

private theorem bsc81FastBool_eq :
    bsc81FastBool = noCandCollisionHsBool newCs81 proxyCs81 anchorSfxs81 := by
  unfold bsc81FastBool newCs81 proxyCs81 anchorSfxs81 dedupCands
  rw [step_withVal (v := vIkAPk) rfl]; dsimp only
  rw [step_withVal (v := vIkBPk) rfl]
  rw [step_withVal (v := vSpkBPk) rfl]
  rw [step_withVal (v := vPqpk) rfl]
  rw [step_withVal (v := vSerIkA) rfl]
  rw [step_withVal (v := vSerIkB) rfl]
  rw [withSecrets4_eq]
  rw [step_withVal (v := vEk1Pk) rfl]
  rw [step_withVal (v := vCt1) rfl]
  rw [step_withHandshakeKeysKnown (rk := vRk1) (ck := vCk1) (pqr := vPqr1) rfl]
  rw [step_withVal (v := vDhs1Pk) rfl]
  rw [step_withVal (v := vDhS1) rfl]
  rw [step_withKdfRk (b1 := vStA1Rk) (b2 := vStA1Cks) rfl]
  rw [step_withVal (v := vSid1) rfl]
  rw [step_withKdfCk (c1 := vStA1'Cks) (c2 := vSeed1) rfl]
  rw [step_withKdfCk (c1 := vStA1''Cks) (c2 := vSeed2) rfl]
  rw [step_withVal (v := vSpqrSt0_s1) rfl]
  rw [step_withVal (v := vSalt1_s1) rfl]
  rw [step_withVal (v := vSpqrSt1_s1) rfl]
  rw [step_withVal (v := vPqMsg1_s1) rfl]
  rw [step_withTrMsgKeys (ck := vMk1.1) (mk := vMk1.2.1) (iv := vMk1.2.2) rfl]
  rw [step_withVal (v := vSym1) rfl]
  rw [step_withVal (v := vWire1 innerWire81Fast) rfl]
  rw [step_withComputeMac (m := vMac1 innerWire81Fast) rfl]
  rw [step_withVal (v := vEncOut1 innerWire81Fast) rfl]
  rw [step_withVal (v := vSpqrSt2_s1) rfl]
  rw [step_withVal (v := vSalt2_s1) rfl]
  rw [step_withVal (v := vPqMsg2_s1) rfl]
  rw [step_withTrMsgKeys (ck := vMk2.1) (mk := vMk2.2.1) (iv := vMk2.2.2) rfl]
  rw [step_withVal (v := vSym2) rfl]
  rw [step_withVal (v := vWire2) rfl]
  rw [step_withComputeMac (m := vMac2) rfl]
  rw [step_withVal (v := vEncOut2) rfl]
  rw [step_withVal (v := vDhBob) rfl]
  rw [step_withKdfRk (b1 := vBobRk2) (b2 := vBobCks) rfl]
  rw [step_withVal (v := vSpqrBob0_s1) rfl]
  rw [step_withVal (v := vSpqrBob1_s1) rfl]
  rw [step_withVal (v := vEk2Pk) rfl]
  rw [step_withVal (v := vCt2) rfl]
  rw [step_withHandshakeKeysKnown (rk := vRk2) (ck := vCk2) (pqr := vPqr2) rfl]
  rw [step_withVal (v := vDhs2Pk) rfl]
  rw [step_withVal (v := vDhS2) rfl]
  rw [step_withKdfRk (b1 := vStA2Rk) (b2 := vStA2Cks) rfl]
  rw [step_withVal (v := vSid2) rfl]
  rw [step_withKdfCk (c1 := vStA2'Cks) (c2 := vSeed5) rfl]
  rw [step_withVal (v := vSpqrSt0_s2) rfl]
  rw [step_withVal (v := vSalt5_s2) rfl]
  rw [step_withVal (v := vSpqrSt1_s2) rfl]
  rw [step_withVal (v := vPqMsg1_s2) rfl]
  rw [step_withTrMsgKeys (ck := vMk5.1) (mk := vMk5.2.1) (iv := vMk5.2.2) rfl]
  rw [step_withVal (v := vSym5) rfl]
  rw [step_withVal (v := vWire5) rfl]
  rw [step_withComputeMac (m := vMac5) rfl]
  rw [step_withVal (v := vEncOut5) rfl]
  rw [step_withKdfRk (b1 := vChain81.1) (b2 := vC81Ck) rfl]
  rw [step_withKdfCk (c1 := vC81'Ck) (c2 := vSeed81) rfl]
  rw [withTrialFour_eq]
  rw [withTrialFour_eq]
  rw [withTrialFour_eq]
  rw [withTrialFour_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withDedupCands_eq]
  rfl

theorem noCandCollision_81_cert :
    noCandCollisionHsBool newCs81 proxyCs81 anchorSfxs81 = true :=
  bsc81FastBool_eq ▸ bsc81FastBool_true

end

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem census_encWire_eq : @Census443Defs.encWire = @CompPrefixInvEnc.encWire := rfl

private theorem forall₂_append_81 {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

theorem noBsc_x81_real {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms' : List Move}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {spqrMsgIdx₂ : UInt32} {spqr₂' : DY.Bytes} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hreach : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability)
    (hns_moves : ∀ m ∈ ms', m.isSetup = false)
    (hp : parsePreKeyWire (wireAt 81) = some p)
    (w : Split81RealWitness i r S g ms' tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
      spqrMsgIdx₂ spqr₂' p) :
    ¬ BobStartCollision i r S g ms' p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) := by
  have hReal := hfit.1.2.2
  obtain ⟨halice, hbob, hopk, hNe, _⟩ := setup_secret_gamma_pins hfit hc
  obtain ⟨hp_none, hp_idx, hp_wire, _⟩ := wireAt81_fields hp
  refine CompExcuse.not_bobStartCollision_of_parts
    (not_kyberMismatchOn_x81_real hfit hc w.hent₂) ?_ ?_
  · -- Obligation 2: `¬ MemoCollisionOn`
    let o₁ := rawOut tr₁
    let stA₁ := rawSt0 tr₁
    let stA₁' := encSt tr₂ stA₁ cl₁
    let stA₁'' := encSt tr₃ stA₁' cl₂
    let o₂ := rawOut tr₄
    let stA₂ := rawSt0 tr₄
    let stA₂' := encSt tr₅ stA₂ cl₅
    let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
    let salt₂ := (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.1
    let salt₅ := DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
    let wire₁ := rawEncWire tr₂ stA₁ cl₁
    let dh_s1 := agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs
    let c81Ck := (kdfRk o₂.keys.rk dh_s1).2
    let c81'Ck := (kdfCk c81Ck).1
    let seed₈₁ := (kdfCk c81Ck).2
    let mkZ := trMsgKeys DY.Spqr.zeroKey seed₈₁
    let mkS1 := trMsgKeys salt₁ seed₈₁
    let mkS2 := trMsgKeys salt₂ seed₈₁
    let mkS5 := trMsgKeys salt₅ seed₈₁
    let pts := plaintextTerms (runVis r ms') ++ ([] : List DY.Bytes)
    let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
    have hwire₁ : gamma i S g wire₁ = innerWire81Fast := by
      have hw := w.hwire₁
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      exact hw.trans hp_wire
    obtain ⟨q₂, hq₂⟩ := wireAt40_parses
    have hwire₂ : gamma i S g (rawEncWire tr₃ stA₁' cl₂) = innerWire40Fast := by
      have hw := w.hwire₂ q₂ hq₂
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_encSt_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      have hq₂_fast : parsePreKeyWire TraceFacts.wire40Fast = some q₂ := by
        rwa [← wireAt40_eq_fast]
      unfold innerWire40Fast; rw [hq₂_fast]; exact hw
    obtain ⟨q₅, hq₅⟩ := sendAt80_parses
    have hwire₅ : gamma i S g (rawEncWire tr₅ stA₂ cl₅) = innerWire80Fast := by
      have hw := w.hwire₅ q₅ hq₅
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      have hq₅_fast : parsePreKeyWire Wire80.wire80Fast = some q₅ := by
        rwa [← sendAt80_eq_fast]
      unfold innerWire80Fast; rw [hq₅_fast]; exact hw
    have hpq₁_ne : gamma i S g
        (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.2 ≠ [] := by
      have hpq := w.hpq₁_ne
      rwa [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob] at hpq
    have hpq₅_ne : gamma i S g
        (DY.Spqr.spqrSend stA₂.spqr (randTerm (tr₅.length + 1) cl₅)).2.2 ≠ [] := by
      have hpq := w.hpq₅_ne
      rwa [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob] at hpq
    have hbob_spqr_raw : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit o₁.keys.pqr spqrB2A)
        (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.2 spqrMsgIdx₂).map Prod.fst =
        some spqr₂' := by
      have h := w.hbob_spqr
      rwa [← WsIdx1Prefix40Enum.census_encSt_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe] at h
    have hs1 := build_s1Covers (pts := pts)
      (tr_bob := tr_bob) (tr₄ := tr₄) (tr₅ := tr₅) (cl₅ := cl₅)
      hfit hSpqr hc
      (w.hek₁.trans rngAt1_eq_fast) w.hent₁ (w.hdhs₁.trans rngAt34_eq_fast)
      (w.hpt₁.trans ptAt35_eq_fast) (List.mem_append_left _ w.hpts_sub.1)
      (by simpa [rngAt36_eq_fast] using w.hcoins₁) hpq₁_ne hwire₁ innerWire81Fast_eq_cert
      (w.hpt₂.trans ptAt38_eq_fast) (List.mem_append_left _ w.hpts_sub.2.1)
      w.hcoins₂ hwire₂
    have hs2 := build_s2Covers (pts := pts) hfit hSpqr hc hs1
      (w.hbob_rng.trans bobRng41_eq_fast) hbob_spqr_raw
      (w.hek₂.trans rngAt44_eq_fast) w.hent₂ (w.hdhs₂.trans rngAt77_eq_fast)
      (w.hpt₅.trans ptAt78_eq_fast) (List.mem_append_left _ w.hpts_sub.2.2)
      (by simpa [rngAt79_eq_fast] using w.hcoins₅) hpq₅_ne hwire₅
    let stBob := bobSt81 r o₁ tr_bob (DY.DiffieHellman.dhPk stA₁.dhs) spqr₂' 1
    let newTerms81 : List DY.Bytes :=
      [o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁] ++
      ([o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr, c81Ck, c81'Ck, randTerm tr₂.length 32] ++
       [mkZ.cipherKey, mkZ.macKey, mkZ.iv, computeMac mkZ.macKey stA₁.myIk stA₁.peerIk wire₁] ++
       [mkS1.cipherKey, mkS1.macKey, mkS1.iv, computeMac mkS1.macKey stA₁.myIk stA₁.peerIk wire₁] ++
       [mkS2.cipherKey, mkS2.macKey, mkS2.iv, computeMac mkS2.macKey stA₁.myIk stA₁.peerIk wire₁] ++
       [mkS5.cipherKey, mkS5.macKey, mkS5.iv, computeMac mkS5.macKey stA₁.myIk stA₁.peerIk wire₁])
    have hsub_new : [ (x81Idx1 r tr₁ tr₂ tr₄ cl₁).ek,
                      (x81Idx1 r tr₁ tr₂ tr₄ cl₁).ct,
                      (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg ] ++
        bobTerms r (honestSalts r ms') p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) ⊆ newTerms81 := by
      have hx_eq : x81Idx1 r tr₁ tr₂ tr₄ cl₁ = ⟨o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁⟩ := by
        unfold x81Idx1
        dsimp only
        rw [iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe, encOut_self_eq_raw]
      have hbkeys : bobKeys r p ⟨o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁⟩ = some o₂.keys := by
        have hk := bobKeys_iniAliceOut_eq (tr := tr₄) (msgTerm := rawEncOut tr₂ stA₁ cl₁) hNe hp_none
        rwa [iniAliceOut_eq_rawOut hNe] at hk
      rw [hx_eq]
      have hbterms :
          bobTerms r (honestSalts r ms') p ⟨o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁⟩ =
            [o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr, c81Ck] ++
            ([c81'Ck] ++
             (honestSalts r ms').flatMap fun salt =>
               [(trMsgKeys salt seed₈₁).cipherKey,
                (trMsgKeys salt seed₈₁).macKey,
                (trMsgKeys salt seed₈₁).iv,
                computeMac (trMsgKeys salt seed₈₁).macKey stA₁.myIk stA₁.peerIk wire₁] ++
               (DY.SymEnc.symDec (trMsgKeys salt seed₈₁).cipherKey (trMsgKeys salt seed₈₁).iv
                 (DY.SymEnc.symEnc
                   (trMsgKeys (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.1
                     (kdfCk stA₁.cks).2).cipherKey
                   (trMsgKeys (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.1
                     (kdfCk stA₁.cks).2).iv
                   (randTerm tr₂.length 32))).toList) := by
        unfold bobTerms
        rw [hbkeys]
        dsimp only [rawEncOut, rawEncWire, rawEncMac]
        rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.parse_honest]
        dsimp only [bobChain]
        change [o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr,
          (createChain o₂.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs) (setupSecret r 2)).2] ++
          (match consumeMessageKey
              { ratchetKey := DY.DiffieHellman.dhPk stA₁.dhs,
                chainKey := (createChain o₂.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs)
                  (setupSecret r 2)).2,
                index := 0, rIdx := 2 } 0 with
           | none => []
           | some (seed, c') =>
             [c'.chainKey] ++
             skippedSeeds
               { ratchetKey := DY.DiffieHellman.dhPk stA₁.dhs,
                 chainKey := (createChain o₂.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs)
                   (setupSecret r 2)).2,
                 index := 0, rIdx := 2 } 0 ++
             (honestSalts r ms').flatMap fun salt =>
               [(trMsgKeys salt seed).cipherKey, (trMsgKeys salt seed).macKey,
                (trMsgKeys salt seed).iv,
                computeMac (trMsgKeys salt seed).macKey (serializedIk (setupPublic r 0))
                  (serializedIk (setupPublic r 2)) wire₁] ++
               (DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
                 (DY.SymEnc.symEnc
                   (trMsgKeys (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.1
                     (kdfCk stA₁.cks).2).cipherKey
                   (trMsgKeys (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.1
                     (kdfCk stA₁.cks).2).iv
                   (randTerm tr₂.length 32))).toList) = _
        have hcc : (createChain o₂.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs) (setupSecret r 2)).2 =
            c81Ck := by
          rw [CompMemoInjGt.setupSecret_2 hNe,
              Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o₂.keys.rk stA₁.dhs
                (randTerm 10 32)]
          rfl
        rw [hcc]
        have hc0_lt : ¬ ((0 : UInt32) < 0) := by decide
        have hc0_jmp : ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat > maxForwardJumps) := by decide
        have hc0_max : ¬ ((0 : UInt32) = u32Max) := by decide
        unfold consumeMessageKey
        simp only [hc0_lt, hc0_jmp, hc0_max, ↓reduceIte]
        have hckAt : chainKeyAt c81Ck ((0 : UInt32).toNat - (0 : UInt32).toNat) = c81Ck := rfl
        have hskip :
            skippedSeeds
              ({ ratchetKey := DY.DiffieHellman.dhPk stA₁.dhs,
                 chainKey := c81Ck, index := 0, rIdx := 2 } : RecvChain) 0 = [] := rfl
        rw [hckAt, hskip, List.append_nil,
            Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe,
            CompMemoInjGt.setupPublic_2 hNe]
        rfl
      rw [hbterms]
      intro u hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hu
      rcases hu with (rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | ⟨salt, hs_mem, hs_u⟩))
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · simp [newTerms81]
      · have hs_cases := w.hsalts salt hs_mem
        rw [← WsIdx1Prefix40Enum.census_encSt_eq,
            ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
            ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
            iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe,
            iniAliceOut_eq_rawOut hNe] at hs_cases
        rcases hs_u with h4 | hdec
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81, mkZ]
          · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81, mkS1, salt₁, o₁, DY.Spqr.spqrIdx]
          · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81, mkS2, salt₂, stA₁, stA₁']
          · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81, mkS5, salt₅, o₂, DY.Spqr.spqrIdx]
        · have hm := symDec_symEnc_toList_sub _ _ _ _ _ hdec
          rw [List.mem_singleton.mp hm]
          simp [newTerms81]
    have hstBob_cov :
        ((gamma i S g (stateAnchorPair ⟨"bob", stBob⟩).1 ++
          gamma i S g (stateAnchorPair ⟨"bob", stBob⟩).2) ∈
          singleRecvAnchorSfxs 2 vStA1''Cks.1) ∧
        Symbolic.BugInjection.Proofs.RealPrims.NoCollision.ListCovers pts shapeFn
          (singleRecvTrStateCands false true vSerIkB vSerIkA vBobRk2 vDhsBob vBobCks vSid1 2
            vSpqrBob1_s1 vDhs1Pk vStA1''Cks 2)
          ((trStateProxyRoots ⟨"bob", stBob⟩).flatMap fun t => (gamma' i S g t).memo) := by
      have hcc1 : createChain o₁.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs) (setupSecret r 2) =
          (stA₁.rk, stA₁.cks) := by
        rw [CompMemoInjGt.setupSecret_2 hNe,
            Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o₁.keys.rk stA₁.dhs (randTerm 10 32)]
        rfl
      have hsid_bob : stBob.sid = stA₁.sid := by
        dsimp only [stBob, bobSt81]
        change DY.Concat.concat (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk stA₁.dhs))
          o₁.keys.rk = _
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]
        rfl
      have hrk_bob : stBob.rk =
          (createChain stA₁.rk (DY.DiffieHellman.dhPk stA₁.dhs) (randTerm tr_bob.length 32)).1 := by
        dsimp only [stBob, bobSt81]; rw [hcc1]
      have hcks_bob : stBob.cks =
          (createChain stA₁.rk (DY.DiffieHellman.dhPk stA₁.dhs) (randTerm tr_bob.length 32)).2 := by
        dsimp only [stBob, bobSt81]; rw [hcc1]
      have hcCk_bob : (kdfCk (chainKeyAt (createChain o₁.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs)
          (setupSecret r 2)).2 (1 : UInt32).toNat)).1 = (kdfCk (kdfCk stA₁.cks).1).1 := by
        rw [hcc1]; rfl
      refine covers_singleRecvTrStateProxyRoots (ls := ⟨"bob", stBob⟩)
        (cLast := { ratchetKey := DY.DiffieHellman.dhPk stA₁.dhs
                    chainKey := (kdfCk (kdfCk stA₁.cks).1).1
                    index := 2
                    rIdx := 2 })
        (partIsAlice := false) (peerIsAlice := true)
        rfl (by dsimp only [stBob, bobSt81]; exact halice)
        (by dsimp only [stBob, bobSt81]; rw [hcCk_bob]; rfl)
        (.inl rfl) (.inl rfl) (.inr (.inr rfl))
        (by dsimp only [stBob, bobSt81]; rw [CompMemoInjGt.setupPublic_2 hNe]; exact hs1.serIkB)
        (by dsimp only [stBob, bobSt81]; rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe]; exact hs1.serIkA)
        (by rw [hrk_bob]; exact hs2.bobRk2)
        hs2.dhsBob
        (by rw [hcks_bob]; exact hs2.bobCks)
        (by rw [hsid_bob]; exact hs1.sid1)
        hs2.spqrBob1
        hs1.dhs1Pk
        hs1.stA1''Cks
    refine fun hmc => ?_
    refine not_memoCollisionOn_of_enum_candHsBool
      (baseTerms := [o₁.ek, o₁.ct, rawEncOut tr₂ stA₁ cl₁, rawEncOut tr₃ stA₁' cl₂,
                     o₂.ek, o₂.ct, rawEncOut tr₅ stA₂ cl₅,
                     randTerm tr₂.length 32, randTerm tr₃.length 32, randTerm tr₅.length 32] ++
                    setupSecrets4)
      (sts := [⟨"alice", stA₁⟩, ⟨"alice", stA₁'⟩, ⟨"alice", stA₁''⟩,
               ⟨"alice", stA₂⟩, ⟨"alice", stA₂'⟩, ⟨"bob", stBob⟩])
      (shapeFn := shapeFn) (newCs := newCs81) (proxyCs := proxyCs81) (anchorSfxs := anchorSfxs81)
      ?_ ?_ ?_ ?_ noCandCollision_81_cert
      (CompExcuse.memoCollisionOn_mono_new hsub_new hmc)
    · -- `henum`
      intro u hu
      rcases w.henum u hu with hA | hsec
      · unfold WsIdx1Prefix81Enum.Split81PrefixAtomGen WsIdx1Prefix81EnumDefs.serAlice
          WsIdx1Prefix81EnumDefs.serBob at hA
        dsimp only at hA
        simp only [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
            ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
            iniAliceOut_eq_rawOut hNe,
            encOut_self_eq_raw, halice, hbob] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [stA₁, rawSt0])
        · exact Or.inl (by simp [stA₁, stA₁', rawSt0])
        · exact Or.inl (by simp [o₂])
        · exact Or.inl (by simp [o₂])
        · exact Or.inl (by simp [stA₂, rawSt0])
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨⟨"alice", stA₁⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁'⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁''⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₂⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₂'⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"bob", stBob⟩, by simp [stBob, o₁, stA₁], rfl⟩
      · exact Or.inl (List.mem_append_right _
          (storedSecrets_sub_setupSecrets4 hNe halice hbob hopk hns_moves hreach u hsec))
    · -- `hNew`
      have hhead3 : List.Forall₂ (ValCovers i S g pts shapeFn)
          [vEk2Pk, vCt2, vEncOut1 innerWire81Fast]
          [o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁] :=
        .cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs1.encOut1 .nil))
      have hhead6 : List.Forall₂ (ValCovers i S g pts shapeFn)
          [vRk2, vCk2, vPqr2, vC81Ck, vC81'Ck, vPt1]
          [o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr, c81Ck, c81'Ck, randTerm tr₂.length 32] :=
        .cons hs2.rk2 (.cons hs2.ck2 (.cons hs2.pqr2
          (.cons hs2.c81Ck (.cons hs2.c81'Ck (.cons hs1.pt1 .nil)))))
      have hw1_fst : (vWire1 innerWire81Fast).1 = innerWire37Cert :=
        (forceListBV8_eq _ _).trans innerWire81Fast_eq_cert
      have htZ := covers_vTrialFour (baseTag := 101) hReal hs1.zeroKey hs2.seed81
        hs1.serIkA hs1.serIkB hs1.wire1
        rfl vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trZ81Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have htS1 := covers_vTrialFour (baseTag := 107) hReal hs1.salt1 hs2.seed81
        hs1.serIkA hs1.serIkB hs1.wire1
        vSalt1_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS1_81Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have htS2 := covers_vTrialFour (baseTag := 113) hReal hs1.salt2 hs2.seed81
        hs1.serIkA hs1.serIkB hs1.wire1
        vSalt2_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS2_81Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have htS5 := covers_vTrialFour (baseTag := 119) hReal hs2.salt5_s2 hs2.seed81
        hs1.serIkA hs1.serIkB hs1.wire1
        vSalt5_s2_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS5_81Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have hall : List.Forall₂ (ValCovers i S g pts shapeFn) newVals81 newTerms81 :=
        forall₂_append_81 hhead3
          (forall₂_append_81
            (forall₂_append_81
              (forall₂_append_81
                (forall₂_append_81 hhead6 htZ)
                htS1)
              htS2)
            htS5)
      exact valCovers_list hall
    · -- `hProxy`
      have hbase_f : List.Forall₂ (ValCovers i S g pts shapeFn) baseVals81
          ([o₁.ek, o₁.ct, rawEncOut tr₂ stA₁ cl₁, rawEncOut tr₃ stA₁' cl₂,
            o₂.ek, o₂.ct, rawEncOut tr₅ stA₂ cl₅,
            randTerm tr₂.length 32, randTerm tr₃.length 32, randTerm tr₅.length 32] ++
           setupSecrets4) :=
        forall₂_append_81
          (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut1 (.cons hs1.encOut2
            (.cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs2.encOut5
              (.cons hs1.pt1 (.cons hs1.pt2 (.cons hs2.pt5 .nil))))))))))
          hs1.secrets4
      have hbase_cov := valCovers_list hbase_f
      have hls1 := (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁⟩)
        (partIsAlice := true) (peerIsAlice := false)
        rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
        hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1Cks hs1.sid1
        hs1.spqrSt0 hs1.spkBPk hs1.ck1).2
      have hls2 := (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁'⟩)
        (partIsAlice := true) (peerIsAlice := false)
        rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
        hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1'Cks hs1.sid1
        hs1.spqrSt1 hs1.spkBPk hs1.ck1).2
      have hls3 := (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁''⟩)
        (partIsAlice := true) (peerIsAlice := false)
        rfl rfl rfl (.inr (.inr rfl)) (.inl rfl) (.inl rfl)
        hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1''Cks hs1.sid1
        hs1.spqrSt2 hs1.spkBPk hs1.ck1).2
      have hls4 := (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₂⟩)
        (partIsAlice := true) (peerIsAlice := false)
        rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
        hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2Cks hs2.sid2
        hs2.spqrSt0_s2 hs1.spkBPk hs2.ck2).2
      have hls5 := (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₂'⟩)
        (partIsAlice := true) (peerIsAlice := false)
        rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
        hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2'Cks hs2.sid2
        hs2.spqrSt1_s2 hs1.spkBPk hs2.ck2).2
      intro x hx
      rw [List.flatMap_append, List.mem_append] at hx
      rcases hx with hx_b | hx_sts
      · obtain ⟨c, hc_m, hcov⟩ := hbase_cov x hx_b
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (mem_dedupCands_sub hc_m)))))), hcov⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
          List.mem_append] at hx_sts
        rcases hx_sts with hx_1 | hx_2 | hx_3 | hx_4 | hx_5 | hx_6
        · obtain ⟨c, hc_m, hcov⟩ := hls1 x hx_1
          exact ⟨c, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ hc_m))))), hcov⟩
        · obtain ⟨c, hc_m, hcov⟩ := hls2 x hx_2
          exact ⟨c, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc_m)))), hcov⟩
        · obtain ⟨c, hc_m, hcov⟩ := hls3 x hx_3
          exact ⟨c, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hc_m))), hcov⟩
        · obtain ⟨c, hc_m, hcov⟩ := hls4 x hx_4
          exact ⟨c, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ hc_m)), hcov⟩
        · obtain ⟨c, hc_m, hcov⟩ := hls5 x hx_5
          exact ⟨c, List.mem_append_left _ (List.mem_append_right _ hc_m), hcov⟩
        · obtain ⟨c, hc_m, hcov⟩ := hstBob_cov.2 x hx_6
          exact ⟨c, List.mem_append_right _ hc_m, hcov⟩
    · -- `hAnchors`
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _
          (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁⟩)
            (partIsAlice := true) (peerIsAlice := false)
            rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
            hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1Cks hs1.sid1
            hs1.spqrSt0 hs1.spkBPk hs1.ck1).1)
      · exact List.mem_append_left _ (List.mem_append_left _
          (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁'⟩)
            (partIsAlice := true) (peerIsAlice := false)
            rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
            hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1'Cks hs1.sid1
            hs1.spqrSt1 hs1.spkBPk hs1.ck1).1)
      · exact List.mem_append_left _ (List.mem_append_left _
          (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₁''⟩)
            (partIsAlice := true) (peerIsAlice := false)
            rfl rfl rfl (.inr (.inr rfl)) (.inl rfl) (.inl rfl)
            hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1''Cks hs1.sid1
            hs1.spqrSt2 hs1.spkBPk hs1.ck1).1)
      · exact List.mem_append_left _ (List.mem_append_right _
          (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₂⟩)
            (partIsAlice := true) (peerIsAlice := false)
            rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
            hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2Cks hs2.sid2
            hs2.spqrSt0_s2 hs1.spkBPk hs2.ck2).1)
      · exact List.mem_append_left _ (List.mem_append_right _
          (covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA₂'⟩)
            (partIsAlice := true) (peerIsAlice := false)
            rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
            hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2'Cks hs2.sid2
            hs2.spqrSt1_s2 hs1.spkBPk hs2.ck2).1)
      · exact List.mem_append_right _ hstBob_cov.1
  · -- Obligation 3: `¬ BobOwnKeyMacGuess` (Call 5 already published `own` in `honestSalts`!)
    rintro ⟨keys, msg, seed, c', own, st', hkeys, _, _, _, hrecv, _, hne_all⟩
    let o₂ := rawOut tr₄
    let stA₂ := rawSt0 tr₄
    have hkeys0 : bobKeys r p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) = some o₂.keys := by
      have hx_eq : x81Idx1 r tr₁ tr₂ tr₄ cl₁ =
          ⟨o₂.ek, o₂.ct, (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg⟩ := by
        unfold x81Idx1; dsimp only; rw [iniAliceOut_eq_rawOut hNe]
      rw [hx_eq]
      have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr₄)
        (msgTerm := (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg) hNe hp_none
      rwa [iniAliceOut_eq_rawOut hNe] at hk
    have hkeys_eq : keys = o₂.keys := Option.some.inj (hkeys.symm.trans hkeys0)
    subst hkeys_eq
    have hspqrIdx_eq : spqrIdx p = 1 := hp_idx.trans spqrIdx81Fast_eq
    rw [hspqrIdx_eq] at hrecv
    have hown_eq := spqrRecv_init_b2a_snd (by decide) hrecv
    subst hown_eq
    obtain ⟨_, _, _, _, k₅, _, _, _, _, _, _, s₅, _, _, _, _, _, _, _, _, _, _, _, _,
      htr₅_take, hget₅, _, _, _, _, henc₅⟩ := w.links.2
    rw [iniAliceStartState_eq_rawSt0 hNe hbob] at henc₅
    have hown_mem :
        (DY.Spqr.spqrSend stA₂.spqr (randTerm (tr₅.length + 1) cl₅)).2.1 ∈ honestSalts r ms' :=
      WsIdx1Split40OwnSalt.spqrSend_mem_honestSalts_of_getElem? htr₅_take hget₅ henc₅
    change (DY.Spqr.spqrSend (DY.Spqr.spqrInit o₂.keys.pqr spqrA2B)
      (randTerm (tr₅.length + 1) cl₅)).2.1 ∈ honestSalts r ms' at hown_mem
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq] at hown_mem
    exact hne_all _ hown_mem rfl

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
