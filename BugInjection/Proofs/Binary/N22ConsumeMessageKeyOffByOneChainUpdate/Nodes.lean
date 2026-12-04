/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Files
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import DyLeanLemmas.DY.EquationalTheory.Concat
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N22ConsumeMessageKeyOffByOneChainUpdateCli` witness `traceKg` under
`natural-22-consume-message-key-off-by-one-chain-update`. The companion direct-ELF implementation
half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet (TRSignalMsg messageVersion parseTrSignalMsg trHonestWireMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (ecKey gamma kyberKey pubBytes randTerm)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen activeBobBaseKeyKg keygenIkSec nextBobBaseKeyKg realOpaqueSem
   runTraceN spqrHeadedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files
  (n22KgFilesA n22KgFilesB)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encMac encOut encSalt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encCiphertext encMsgKeys encPqMsg encSalt_iniAliceStartState_eq_spqrChainKey)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_symEnc_real hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (SameSetupAsHB buildDagAndAnchor38Fast_eq canonicalOut canonicalStA cBBytes encCipFast encMacFast
   encOutFast hbAliceId inDag_core38 pkDhsFast sentWireInnerBytes spqr0Fast spqr0_cB_fuelOk
   whisperMsgKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (gamma'_spqrSendMsg_real spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
  (n22LeakKey1 n22LeakKey1_eq_fast n22LeakSpqr n22LeakSpqr_eq_fast n22PrefixEvents n22StopCoins
   n22StopCoins_eq_fast n22StopEv n22SuffixEvents n22Trace_eq not_explains_n22_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (cmdEq cmdEq_eq_true_iff extractBobPub_of_partyPublicMatches)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   noBareRand16_agree_dhPk noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk
   noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf noBareRand16_serializedIk noBareRand16_trMsgKeys
   pqxdhSerNameBytes realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (cleanGhost38Kg cleanPrefix38EventsKg_of_check cleanPrefix38Kg_explains
   not_bobStartCollidesKeygen_clean38_of_encWire realCoins38_swap16_clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38 encOutVal38_eq hbAliceId_len32 pk0Val38 pk0Val38_eq pkEkVal38 pkEkVal38_eq
   ptBytes_lt32 sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 setupTraceN_length_34 ssClean38 step0Clean38 step1Clean38_ok_and_next
   visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_env noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_recv_rejected
   noCollisionFromKg_run not_nextEventCollidesKeygen_prekey_start specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (length_kdfExtract length_trunc8)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (trunc8Length_eq_8 view_pack_none)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def dummyEnvEvent : EnvEvent := .leak "" []

private def n22Ev0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent

private def n22Ev1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent

private def n22Ev2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private def n22Leak0Kg : EnvEvent :=
  match traceKg with | _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent

private def n22Leak1Kg : EnvEvent :=
  match traceKg with | _ :: _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent

private def n22Ev3Kg : RunEvent :=
  match traceKg with | _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run n22Ev0Kg, .run n22Ev1Kg, .run n22Ev2Kg,
      .env n22Leak0Kg, .env n22Leak1Kg, .run n22Ev3Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_n22 : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N22ConsumeMessageKeyOffByOneChainUpdateCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem n22_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n22KgFilesA) (filesOf n22KgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_events_compat_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 setup.kyberPk fun kpk =>
     forceListBV8 setup.kyberSec fun ksec =>
      checkEventsCompat
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩
        ⟨setup.aliceId, setup.bobId, setup.spk, setup.spkSig, kpk, setup.kyberPkSig, ksec,
          setup.regIdA, setup.regIdB, setup.spkId, setup.kpkId, setup.kyberCts,
          setup.torsionShifts, setup.withOpk, setup.opkId, setup.opk⟩
        traceKg
        ([DY.Libsignal.HwEvents.CliEvent.run
            { party := "alice",
              cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
              input := Symbolic.BugInjection.hexBytes.go
                Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit
                Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunChars,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC0Coins,
              exit := some (0, []) },
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "alice",
              cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
              input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Pt,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Coins,
              exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out) },
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "bob",
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
              input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Coins,
              exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Out) }] ++
         [DY.Libsignal.HwEvents.CliEvent.env (.leak "bob"
            Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22LeakKey1Fast),
          DY.Libsignal.HwEvents.CliEvent.env (.leak "bob"
            Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22LeakSpqrFast),
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "bob",
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
              input := [],
              coins := Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22StopCoinsFast,
              exit := some (1, []) }])) = true := by
  rfl_kernel

private theorem n22_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22Trace = true
  rw [n22Trace_eq]
  unfold n22PrefixEvents n22SuffixEvents evInit evSend evRecv n22StopEv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out,
    n22LeakKey1_eq_fast, n22LeakSpqr_eq_fast, n22StopCoins_eq_fast]
  have h := n22_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

set_option maxRecDepth 400000 in
private theorem n22_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup n22Ev0Kg n22Ev1Kg = true := by
  rfl_kernel

private def checkHonestRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input, parsePreKeyWire sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) &&
    (p.signedPreKeyId == 1#32) &&
    (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) &&
    (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) &&
    (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (p.message == encOutVal38) &&
    ((preKeySpqrIndex p == 0) || (preKeySpqrIndex p == 1))
  | _, _ => false

set_option maxRecDepth 400000 in
private theorem n22_recv_check :
    checkHonestRecv38Kg n22Ev2Kg = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

set_option maxRecDepth 400000 in
private theorem n22_col_hs :
    noCandCollisionHsBool
      ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++ [])
      (Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
       Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val)
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_col_extra :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++ [])
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_col_check :
    checkNoCollision38Kg [] keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  refine ⟨n22_col_hs, ?_⟩
  have h := n22_col_extra
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

private theorem pubBytes_eq_x25519PubBytesFast {interp : ExternInterpretation} {sk : HwBytes}
    (hreal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp) (hlen : sk.length = 32) :
    pubBytes interp sk = Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast sk :=
  Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hreal hlen

private theorem spqrHeadedKg_trunc8 (x : DY.Bytes) :
    spqrHeadedKg (DY.Trunc.trunc8 x) = false := by
  change spqrHeadedKg (({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack) = false
  unfold spqrHeadedKg
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

private theorem encMacFast_len8 : encMacFast.length = 8 := by
  unfold encMacFast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encHmacFast
  rw [List.length_take, hmacSha256Fast_length]
  decide

private theorem noBareRand16_clean38_local {interp : ExternInterpretation}
    {ks : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    NoBareRand16 interp ks g o.ek ∧
    NoBareRand16 interp ks g o.ct ∧
    NoBareRand16 interp ks g o.keys.pqr ∧
    NoBareRand16 interp ks g stA.dhs ∧
    NoBareRand16 interp ks g stA.cks ∧
    NoBareRand16 interp ks g stA.spqr ∧
    NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (randTerm tr₂.length 32) := by
  intro tr₁ tr₂ o stA pq
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have nr0 : NoBareRand16 interp ks g (randTerm 0 32) := .rand 0 32 (by omega)
  have nr5 : NoBareRand16 interp ks g (randTerm 5 32) := .rand 5 32 (by omega)
  have nr10 : NoBareRand16 interp ks g (randTerm 10 32) := .rand 10 32 (by omega)
  have nrEk : NoBareRand16 interp ks g (randTerm tr₁.length 32) := .rand _ 32 (by omega)
  have nrE0 : NoBareRand16 interp ks g (randTerm (tr₁.length + 1) 32) := .rand _ 32 (by omega)
  have nrDhs : NoBareRand16 interp ks g (randTerm (tr₁.length + 2) 32) := .rand _ 32 (by omega)
  have nrPt : NoBareRand16 interp ks g (randTerm tr₂.length 32) := .rand _ 32 (by omega)
  have nrC : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64) := .rand _ 64 (by omega)
  have nEk : NoBareRand16 interp ks g o.ek := NoBareRand16.dhPk nrEk
  have nCt : NoBareRand16 interp ks g o.ct := .kemEncap .kemPk_rand16 nrE0
  have nSs : NoBareRand16 interp ks g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 :=
    .kemSS .kemPk_rand16 nrE0
  have nIkm := noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
    (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk) (fun _ h => by cases h) nSs
  have nRk0 : NoBareRand16 interp ks g o.keys.rk := (noBareRand16_pqxdhKdf nIkm).1
  have nPqr0 : NoBareRand16 interp ks g o.keys.pqr := (noBareRand16_pqxdhKdf nIkm).2.2
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (NoBareRand16.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk := noBareRand16_serializedIk (NoBareRand16.dhPk nr5)
  have nDh4 := noBareRand16_agree_dhPk nr10 nrDhs
  have nCks0 : NoBareRand16 interp ks g stA.cks := (noBareRand16_kdfRk nRk0 nDh4).2
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nPqr0 (.lit _)
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    dsimp only [stA, canonicalStA]
    rw [encSalt_iniAliceStartState_eq_spqrChainKey]
    exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  have nSeed0 : NoBareRand16 interp ks g (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2 :=
    (noBareRand16_kdfCk nCks0).2
  have nAkCk := (noBareRand16_trMsgKeys nEncSalt nSeed0).1
  have nAkMk := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.1
  have nAkIv := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (NoBareRand16.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  have nOut : NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) :=
    NoBareRand16.concat nWire nMac
  exact ⟨nEk, nCt, nPqr0, nrDhs, nCks0, nSpqr0, nWire, nMac, nOut, nrPt⟩

private theorem ev3_cmd :
    n22Ev3Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl

private theorem ev3_rejected : ∀ out, n22Ev3Kg.exit ≠ some (0, out) := by
  intro out h
  change some (1, []) = some (0, out) at h
  cases h

/-- `N22ConsumeMessageKeyOffByOneChainUpdateCli.traceKg` admits no valid symbolic explanation or
collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record
state permitted by `KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation via `ForwardProj.not_explainsKeygen_of_legacy`
    intro interp r hfit gN ssN visN hexp
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hks hdirA hdirB hexp
    subst hks
    have hcompat : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.KeygenCompatLegacy
        keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n22_compat
    refine not_explainsKeygen_of_legacy hc hreal hcompat n22_events_compat ?_ gN ssN visN hexp
    intro interp' r0 S g0 ss0 vis0 hpinned _ hexp0
    exact not_explains_n22_real hpinned hexp0
  · -- `NoCollisionFromKg` over the 6 events
    intro interp r hfit
    obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hwf hks hdirA hdirB
    subst hks
    have hcompat : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.KeygenCompatLegacy
        keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n22_compat
    have hpre := cleanPrefix38EventsKg_of_check n22_pre_check
    have hA : keygenSetup.alice = "alice" := hcompat.1
    have hB : keygenSetup.bob = "bob" := hcompat.2.1
    have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
    have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_n22.hopk]; rfl
    rw [traceKg_eq]
    -- Call 0: `alice init`
    refine noCollisionFromKg_init hpre.2.1 ?_
    simp only [List.nil_append]
    -- Call 1: `alice send "hello bob"` (`len = 9 < 32`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hnoSR : checkNoExit0SendRecv [CliEventKg.run n22Ev0Kg] = true := by
        unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl
      have hpt : n22Ev1Kg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hex
    -- Call 2: `bob recv` (canonical clean PreKey `encOut`, fresh `bobStart`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hrecv := n22_recv_check
      unfold checkHonestRecv38Kg at hrecv
      simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
      obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
      rcases hp : parsePreKeyWire n22Ev2Kg.input with _ | p
      · rw [hp] at hmatch; cases hmatch
      rcases hq₀ : parsePreKeyWire sentWireFast with _ | q₀
      · rw [hp, hq₀] at hmatch; cases hmatch
      rw [hp, hq₀] at hmatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
        hver_i⟩, hpq_i⟩, hpm⟩, hspqrIdx⟩ := hmatch
      obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
      rcases hinp : n22Ev2Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hp; cases hp
      have htag : tag ≠ wireWhisperTag := by
        rw [hinp] at hRecvHead; simpa using hRecvHead
      have hnotAct : ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
          (activeBobBaseKeyKg keygenSetup ([.run n22Ev0Kg] ++ [.run n22Ev1Kg])) p := by
        have hbobBk : activeBobBaseKeyKg keygenSetup ([.run n22Ev0Kg] ++ [.run n22Ev1Kg]) = none := by
          unfold activeBobBaseKeyKg nextBobBaseKeyKg
          simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
          rw [hpre.2.2.2.1, hpre.2.1,
            hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          rfl
        rw [hbobBk]; rintro ⟨h, _⟩; cases h
      have hPub := hex.1
      have hBob := extractBobPub_of_partyPublicMatches hc hcompat hPub.2
      have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat sameSetupAsHB_n22 hBob
      obtain ⟨hCleanExp, hCleanNoRC⟩ :=
        cleanPrefix38Kg_explains hc hreal hwf hPub hcompat sameSetupAsHB_n22 hpre
      let tr₁ := DY.Libsignal.Composed.Refinement.Keygen.setupTraceN keygenSetup
      let tr₂ := step0Clean38.next tr₁
      let o := canonicalOut tr₁
      let stA := canonicalStA tr₁
      let g := cleanGhost38Kg keygenSetup
      let S := realOpaqueSem interp
      let Ssw := swap16Sem interp keygenSetup
      let gsw := swap16Ghost g
      have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
      have h45 : (45 : Nat) = tr₂.length + 2 := by omega
      have h16 : g.σ 16 64 = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed
          keygenSetup.coinsB := by simp [g, cleanGhost38Kg,
            DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
      have hNBs := noBareRand16_clean38_local (interp := interp) (ks := keygenSetup) (g := g)
        hA hB hnA hnB
      have hSpqrSwap := realSpqrSemantics_swap16Sem interp keygenSetup
      have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
      let xMsg := encOut tr₂ stA 64 45
      let msg : TRSignalMsg :=
        { wire := encWire tr₂ stA 64 45
          mac := encMac tr₂ stA 64 45
          version := messageVersion
          ratchetKey := DY.DiffieHellman.dhPk stA.dhs
          counter := 0
          ciphertext := encCiphertext tr₂ stA 64 45
          pqRatchet := encPqMsg tr₂ stA 64 }
      have hmac_len : (encMac tr₂ stA 64 45).length = DY.Trunc.trunc8Length := by
        unfold encMac DY.Libsignal.TripleRatchet.computeMac DY.Libsignal.TripleRatchet.hmac
        rw [length_trunc8, length_kdfExtract, trunc8Length_eq_8]
        rfl
      have hparse_xMsg : parseTrSignalMsg xMsg = some msg := by
        have hl : (DY.Concat.concat (encWire tr₂ stA 64 45) (encMac tr₂ stA 64 45)).length -
            DY.Trunc.trunc8Length = (encWire tr₂ stA 64 45).length := by
          rw [DY.Concat.length_concat, hmac_len, Nat.add_sub_cancel]
        unfold parseTrSignalMsg
        dsimp only [xMsg, encOut]
        rw [hl, DY.Concat.split_concat]
        simp only [bind, Option.bind, encWire, trHonestWireMsg,
          DY.TrWire.trWireMsgFields?_trWireMsg]
        rfl
      have hNB_wire : NoBareRand16 interp keygenSetup g (encWire tr₂ stA 64 45) := by
        rw [h45]; exact hNBs.2.2.2.2.2.2.1
      have hNB_mac : NoBareRand16 interp keygenSetup g (encMac tr₂ stA 64 45) := by
        rw [h45]; exact hNBs.2.2.2.2.2.2.2.1
      have hNB_xMsg : NoBareRand16 interp keygenSetup g xMsg := by
        dsimp only [xMsg]; rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.1
      have hCov_xMsg :
          Symbolic.BugInjection.Proofs.RealPrims.NoCollision.ListCovers
            [randTerm tr₂.length 32]
            (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.shapeFn38 interp Ssw gsw tr₁ tr₂ 64)
            (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.allDagCands38 ++ [])
            (DY.Libsignal.Composed.Refinement.gamma' interp Ssw gsw xMsg).memo := by
        rw [List.append_nil]; dsimp only [xMsg]; rw [h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      have hNoBob := not_bobStartCollidesKeygen_clean38_of_encWire hc hreal hcompat
        sameSetupAsHB_n22 hBob hopk hkpkId hspqrIdx hparse_xMsg rfl rfl rfl rfl
        hNB_xMsg hCov_xMsg n22_col_check
      -- Prove `⟨o.ek, o.ct, xMsg⟩ ∈ preKeyRepresentationsOnKeygen`
      obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
      obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ :=
        Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.gamma_o_ek_ct_real hreal hPinsSwap
      have hγ_ek : gamma interp S g o.ek = pkEkVal38 := by
        rw [gamma_swap16_eq h16 hNBs.1, hγ_ek_sw, pkEkVal38_eq]
      have hγ_ct : gamma interp S g o.ct = compKyberCt0 := by
        rw [gamma_swap16_eq h16 hNBs.2.1, hγ_ct_sw]
      have hγ_wire : gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes := by
        rw [gamma_swap16_eq h16 hNB_wire, h45]; exact hPinsSwap.hencWire
      have hγ_mac : gamma interp S g (encMac tr₂ stA 64 45) = encMacFast := by
        rw [gamma_swap16_eq h16 hNB_mac, h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hγ_xMsg : gamma interp S g xMsg = encOutVal38 := by
        rw [gamma_swap16_eq h16 hNB_xMsg, encOutVal38_eq]
        dsimp only [xMsg]; rw [h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hpubA : pubBytes interp (keygenIkSec keygenSetup.coinsA) = pk0Val38 := by
        have hikA : keygenIkSec keygenSetup.coinsA = hbAliceId :=
          hcompat.2.2.2.2.2.2.2.2.1.trans sameSetupAsHB_n22.haliceId
        rw [hikA, pubBytes_eq_x25519PubBytesFast hreal hbAliceId_len32]
        exact pk0Val38_eq.symm
      have hγ_cip : gamma interp S g msg.ciphertext = encCipFast := by
        have hNB_cip : NoBareRand16 interp keygenSetup g msg.ciphertext := by
          have hNB_seed := (noBareRand16_kdfCk hNBs.2.2.2.2.1).2
          have hNB_salt : NoBareRand16 interp keygenSetup g (encSalt tr₂ stA 64 45) := by
            dsimp only [stA, canonicalStA]
            rw [h45, encSalt_iniAliceStartState_eq_spqrChainKey]
            exact .spqrChainKey hNBs.2.2.1 (.lit _) (.lit _)
          exact .sym ((noBareRand16_trMsgKeys hNB_salt hNB_seed).1)
            ((noBareRand16_trMsgKeys hNB_salt hNB_seed).2.2)
            hNBs.2.2.2.2.2.2.2.2.2
        rw [gamma_swap16_eq h16 hNB_cip]
        dsimp only [msg, encCiphertext]
        rw [h45]
        have dAkCk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dAkIv := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hk32 : (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey).length = 32 := by
          rw [dAkCk.1]; exact hmacSha256Fast_length _ _
        have hiv16 : 16 ≤ (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv).length := by
          rw [dAkIv.1]
          change 16 ≤ (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast _ _).length
          unfold Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast
          rw [forceListBV8_eq]
          have := hmacSha256Fast_length
            Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
            (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
              Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
              whisperMsgKeysBytes ++ (whisperMsgKeysBytes ++ [3#8]))
          omega
        rw [gamma_symEnc_real Ssw gsw hreal hk32 hiv16, dAkCk.1, dAkIv.1, hPinsSwap.hpt]; rfl
      have hγ_rk : gamma interp S g msg.ratchetKey = pkDhsFast := by
        rw [gamma_swap16_eq h16 (NoBareRand16.dhPk hNBs.2.2.2.1)]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hγ_pq : gamma interp S g msg.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
        have hNB_pq : NoBareRand16 interp keygenSetup g msg.pqRatchet :=
          .spqrSendMsg hNBs.2.2.2.2.2.1 (.rand _ 64 (by omega))
        rw [gamma_swap16_eq h16 hNB_pq]
        have hspqr0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
        have hfuel : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFuelOk
            defaultKyberFuel (gamma interp Ssw gsw stA.spqr)
            (gamma interp Ssw gsw (randTerm (tr₂.length + 1) 64)) = true := by
          rw [hspqr0, hPinsSwap.hcoins]; exact spqr0_cB_fuelOk
        have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp gsw hSpqrSwap hfuel)
        dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode, gsw, tr₂, tr₁] at hsm
        rw [← gamma, ← gamma, ← gamma, hspqr0, hPinsSwap.hcoins] at hsm
        exact hsm
      have hpm_eq : p.message = sentWireInnerBytes ++ encMacFast := by
        rw [hpm, encOutVal38_eq]; rfl
      have hRep :
          (⟨o.ek, o.ct, xMsg⟩ : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg) ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
              interp keygenSetup S g (runTraceN keygenSetup ssClean38) (tag :: body) := by
        have hp' : parsePreKeyWire (tag :: body) = some p := hinp ▸ hp
        refine ⟨hk_ek, hk_ct, hk_encOut, ?_, p, hp', msg, hparse_xMsg, ?_, ?_,
          spqrHeadedKg_trunc8 _, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨p, hp', hbk.trans (congrArg ecKey hγ_ek.symm),
            hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
            hpm.trans hγ_xMsg.symm, hver, hspkId,
            ⟨1#32, hkpkId, by decide, by change 1 ≤ keygenSetup.nB + 1; omega⟩,
            hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp', hopk⟩⟩
        · rw [hpm_eq, List.length_append, encMacFast_len8, Nat.add_sub_cancel, List.take_left' rfl]
          exact hγ_wire
        · rw [hpm_eq, List.length_append, encMacFast_len8, Nat.add_sub_cancel, List.drop_left' rfl]
          exact hγ_mac
        · rw [hγ_cip, hct_i, hq_ct]
        · rw [hγ_rk, hrk_i, hq_rk]
        · rw [hγ_pq, hpq_i, hq_pq]
        · rw [hcnt_i, hq_cnt]; rfl
        · rw [hver_i, hq_ver]; rfl
      exact not_nextEventCollidesKeygen_prekey_start hRecvCmd hinp htag (hinp ▸ hp) hnotAct
        (by simpa using hCleanExp) (by simpa using hCleanNoRC) hRep hNoBob
    -- Leaks 0 and 1 (`.env (.leak "bob" ...)`)
    refine noCollisionFromKg_env ?_
    refine noCollisionFromKg_env ?_
    -- Call 3: `bob recv ""` (`exit = some (1, [])`)
    refine noCollisionFromKg_recv_rejected ev3_cmd ev3_rejected ?_
    exact noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Nodes
