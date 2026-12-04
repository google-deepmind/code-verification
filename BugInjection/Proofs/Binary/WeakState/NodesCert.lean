/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc81
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80

/-!
Isolated kernel-certified disjointness certificates (`ws81Extra_cert` and `ws81DhCerts`) for Call 6
of `Cheval26WeakStateIdx1Cli`, kept in a standalone lightweight module so peak RSS stays well below
the 16 GiB per-module budget.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberPk compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry candPairSafe)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
  (anchorSfxs81 newCs81 proxyCs81)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesBytesDisjointBool shiftExtraLeavesDisjointBool shiftExtraLeavesKg)

/-- Candidate entries for the 8 DH public keys in Call 6 (`dhKeysWs8`). -/
@[expose] def dhCandsWs8 : List CandEntry :=
  [{ shapeTag := 5, ai := true, isPt := false, bytes := ikAPkCert },
   { shapeTag := 6, ai := true, isPt := false, bytes := ikBPkCert },
   { shapeTag := 7, ai := true, isPt := false, bytes := spkBPkCert },
   { shapeTag := 11, ai := true, isPt := false, bytes := ek1PkCert },
   { shapeTag := 22, ai := true, isPt := false, bytes := dhs1PkCert },
   { shapeTag := 63, ai := true, isPt := false, bytes := dhsBobPkCert },
   { shapeTag := 69, ai := true, isPt := false, bytes := ek2PkCert },
   { shapeTag := 80, ai := true, isPt := false, bytes := dhs2PkCert }]

private def ws81ExtraAndDhCheck (allCs : List CandEntry) (sfxs : List HwBytes)
    (extra : List (Nat × Nat × HwBytes)) : Bool :=
  shiftExtraLeavesBytesDisjointBool (allCs.map (·.bytes))
    ((allCs.filter (fun c => c.ai && !(c.shapeTag == 41 && c.bytes.length == 1))).map (·.bytes))
    sfxs extra &&
  dhCandsWs8.all (fun c₁ => allCs.all (fun c₂ => candPairSafe c₁ c₂)) &&
  dhCandsWs8.all (fun c₁ => dhCandsWs8.all (fun c₂ => candPairSafe c₁ c₂)) &&
  shiftExtraLeavesDisjointBool dhCandsWs8 sfxs extra

private def ws81ExtraFastBool : Bool :=
  forceListBV8 keygenSetup.coinsA fun cA =>
  forceListBV8 keygenSetup.coinsB fun cB =>
  let ksFast : KeygenSetup :=
    ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
     keygenSetup.nA, keygenSetup.nB, cA, cB⟩
  let extra := shiftExtraLeavesKg ksFast false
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
    ws81ExtraAndDhCheck
      (newCs ++ ((baseVals.flatMap Prod.snd) ++ stC1 ++ stC2 ++ stC3 ++ stC4 ++ stC5 ++ stC6))
      (singleRecvAnchorSfxs 1 ck1.1 ++
       singleRecvAnchorSfxs 1 ck2.1 ++
       singleRecvAnchorSfxs 2 stA1''Cks.1)
      extra

set_option maxRecDepth 400000 in
private theorem ws81ExtraFastBool_true : ws81ExtraFastBool = true := by
  rfl_kernel

section
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc ws81ExtraAndDhCheck
  shiftExtraLeavesDisjointBool shiftExtraLeavesKg singleRecvTrStateCands

private theorem ws81ExtraFastBool_eq :
    ws81ExtraFastBool =
      ws81ExtraAndDhCheck (newCs81 ++ proxyCs81) anchorSfxs81
        (shiftExtraLeavesKg keygenSetup false) := by
  unfold ws81ExtraFastBool newCs81 proxyCs81 anchorSfxs81 dedupCands
  rw [forceListBV8_eq, forceListBV8_eq]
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

private theorem ws81ExtraAndDh_cert :
    ws81ExtraAndDhCheck (newCs81 ++ proxyCs81) anchorSfxs81
      (shiftExtraLeavesKg keygenSetup false) = true :=
  ws81ExtraFastBool_eq ▸ ws81ExtraFastBool_true
end

theorem ws81Extra_cert :
    shiftExtraLeavesBytesDisjointBool ((newCs81 ++ proxyCs81).map (·.bytes))
      (((newCs81 ++ proxyCs81).filter
        (fun c => c.ai && !(c.shapeTag == 41 && c.bytes.length == 1))).map (·.bytes))
      anchorSfxs81 (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := ws81ExtraAndDh_cert
  unfold ws81ExtraAndDhCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem ws81DhCerts :
    (∀ c₁ ∈ dhCandsWs8, ∀ c₂ ∈ newCs81 ++ proxyCs81, candPairSafe c₁ c₂ = true) ∧
    (∀ c₁ ∈ dhCandsWs8, ∀ c₂ ∈ dhCandsWs8, candPairSafe c₁ c₂ = true) ∧
    shiftExtraLeavesDisjointBool dhCandsWs8 anchorSfxs81
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := ws81ExtraAndDh_cert
  unfold ws81ExtraAndDhCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun c₁ hc₁ c₂ hc₂ => List.all_eq_true.mp (List.all_eq_true.mp h.1.1.2 c₁ hc₁) c₂ hc₂,
         fun c₁ hc₁ c₂ hc₂ => List.all_eq_true.mp (List.all_eq_true.mp h.1.2 c₁ hc₁) c₂ hc₂,
         h.2⟩

end Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert
