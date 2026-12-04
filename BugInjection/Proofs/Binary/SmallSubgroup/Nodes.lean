/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.SmallSubgroup.Witness
public import BugInjection.Proofs.Binary.SmallSubgroup.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompRX0Split38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Cheval26SmallSubgroupHighBitCli` witness `traceKg` under `cheval26-small-subgroup`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHState agree encodeEC encodeKEM pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet (TRState kdfCk)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost VisEntry ecKey eventIdx gamma gamma' isAliceDone kyberCoinEntries kyberKey opaqueNode
   pubBytes randTerm rngEntry)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen KeygenSetup PreKeyRepKg bobPqskTerm? bobTrialsKeygen keygenIkSec
   keygenLrKyberSeed keygenSpkSec plaintextTermsKg realOpaqueSem runTraceN setupTraceN spqrHeadedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files (ssKgFilesA ssKgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice (iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (encParsedMsg parseTrSignalMsg_encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encCiphertext encMsgKeys encPqMsg encSalt_iniAliceStartState_eq_spqrChainKey
   spqrSend_spqrInit_key)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Split38 (attackerKnows_torsionVariant)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (highBitWireBytes highBitWireBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_randTerm_nz gamma_symEnc_real hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry ListCovers listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (allDagCands38 anchorSfxs38 anchors_mem_anchorSfxs38 buildDagAndAnchor38Fast
   buildDagAndAnchor38Fast_eq cBBytes canonicalOut canonicalStA encCipFast encMacFast encOutFast
   gamma_o_ek_ct_real inDag_core38 inDag_mono inDag_variant0 listCovers_flatMap_of_forall
   listCovers_proxyRoots38 pkDhsFast proxyRoots38 sentWireInnerBytes shapeFn38 spqr0Fast
   spqr0_cB_fuelOk trStateProxyRoots_sub_proxyRoots38 whisperMsgKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma'_spqrSendMsg_real spqrSendFuelOk spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (cliEvents cliEvents_eq evInit evRecv evSend recvMsg38_eq_ss_highBitWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (hbExtraCs pkEkVar1Lit sameSetupAsHB_hb variantBytes_pkEkFast_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil slowNat_serialize_succ
   slowNat_serialize_zero slowString_serialize_eq uint32_serialize_singleton view_pack_none
   x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   cleanGhost38Kg cleanPrefix38EventsKg_of_check encOutVal38 keygenCompatLegacy_of_check pk0Val38
   specHalfKeygen_of_preKey3Call ssClean38 step0Clean38 step1Clean38 visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (cmdEq cmdEq_eq_true_iff)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq noBareRand16_agree_dhPk
   noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk noBareRand16_pqxdhIkm
   noBareRand16_pqxdhKdf noBareRand16_serializedIk noBareRand16_trMsgKeys
   not_kyberMismatchOnKeygen_compKyberRow0 not_memoCollisionOnKeygen_of_candHsBool_swap16
   realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38_eq hbAliceId_len32 pk0Val38_eq sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 pqxdhState_clean38_cases setupTraceN_length_34 step1Clean38_ok_and_next
   stepView_step0Clean38 stepView_step1Clean38 storedStatesN_clean38)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def ssEv0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent

private def ssEv1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent

private def ssEv2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run ssEv0Kg, .run ssEv1Kg, .run ssEv2Kg] := rfl

private theorem x25519TorsionVariant_dhPk_1_0 (s : DY.Bytes) :
    DY.X25519.x25519TorsionVariant (DY.DiffieHellman.dhPk s) 1 0 =
      ({ key := DY.DiffieHellman.dhPk s, variation := 1, torsion := 0 } :
        DY.X25519.Variant.SubF DY.Bytes).pack := by
  unfold DY.X25519.x25519TorsionVariant
  have h1 : ¬ ((1 : Fin 4) = 0) := by decide
  simp only [h1, false_and, ↓reduceIte, x25519Key_dhPk_eq]

private theorem spqrHeadedKg_trunc8 (t : DY.Bytes) : spqrHeadedKg (DY.Trunc.trunc8 t) = false := by
  unfold spqrHeadedKg
  rw [show DY.Trunc.trunc8 t = ({ input := t } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl]
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase.length_hmacWith_32 _ _ _

private theorem extraLeavesDisjointBool_dup_left {cs extraCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h : extraLeavesDisjointBool (cs ++ extraCs) anchorSfxs extraLeaves = true) :
    extraLeavesDisjointBool (cs ++ (cs ++ extraCs)) anchorSfxs extraLeaves = true := by
  unfold extraLeavesDisjointBool at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, ?_⟩
  · rw [List.all_eq_true] at h1 ⊢
    intro e he
    have h1e := List.all_eq_true.mp (h1 e he)
    rw [List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h1e c (List.mem_append_left _ hc1)
    · exact h1e c hc2
  · rw [List.all_eq_true] at h5 ⊢
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h5 c (List.mem_append_left _ hc1)
    · exact h5 c hc2

private theorem checkNoCollision38Kg_elim {extraCs : List CandEntry} {ks : KeygenSetup}
    (h : checkNoCollision38Kg extraCs ks = true) :
    Symbolic.BugInjection.Proofs.RealPrims.NoCollision.noCandCollisionHsBool
      (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true ∧
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ extraCs))
      anchorSfxs38 (extraSetupLeavesKg ks) = true := by
  unfold checkNoCollision38Kg at h
  rw [buildDagAndAnchor38Fast_eq] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, extraLeavesDisjointBool_dup_left h.2⟩

private theorem noBareRand16_clean38_core {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    NoBareRand16 interp ks g o.ek ∧
    NoBareRand16 interp ks g o.ct ∧
    NoBareRand16 interp ks g o.keys.rk ∧
    NoBareRand16 interp ks g o.keys.ck ∧
    NoBareRand16 interp ks g o.keys.pqr ∧
    NoBareRand16 interp ks g stA.myIk ∧
    NoBareRand16 interp ks g stA.peerIk ∧
    NoBareRand16 interp ks g stA.rk ∧
    NoBareRand16 interp ks g stA.dhs ∧
    NoBareRand16 interp ks g stA.cks ∧
    NoBareRand16 interp ks g stA.sid ∧
    NoBareRand16 interp ks g stA.spqr ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).cks ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr ∧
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
  have nIkm : NoBareRand16 interp ks g
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
        (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
        (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))
        none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2) :=
    noBareRand16_pqxdhIkm (noBareRand16_agree_dhPk nr10 nr0)
      (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk) (fun _ h => nomatch h) nSs
  have nRk0 : NoBareRand16 interp ks g o.keys.rk := (noBareRand16_pqxdhKdf nIkm).1
  have nCk0 : NoBareRand16 interp ks g o.keys.ck := (noBareRand16_pqxdhKdf nIkm).2.1
  have nPqr0 : NoBareRand16 interp ks g o.keys.pqr := (noBareRand16_pqxdhKdf nIkm).2.2
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (NoBareRand16.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk :=
    noBareRand16_serializedIk (NoBareRand16.dhPk nr5)
  have nDh4 : NoBareRand16 interp ks g
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)) :=
    noBareRand16_agree_dhPk nr10 nrDhs
  have nStARk : NoBareRand16 interp ks g stA.rk := (noBareRand16_kdfRk nRk0 nDh4).1
  have nCks0 : NoBareRand16 interp ks g stA.cks := (noBareRand16_kdfRk nRk0 nDh4).2
  have nSid : NoBareRand16 interp ks g stA.sid :=
    NoBareRand16.concat (NoBareRand16.dhPk nrDhs) nRk0
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nPqr0 (.lit _)
  have nCks1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).cks :=
    (noBareRand16_kdfCk nCks0).1
  have nSpqr1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr :=
    .spqrSendState nSpqr0 nrC
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    rw [encSalt_self]
    change NoBareRand16 interp ks g (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr _) _).2.1
    rw [spqrSend_spqrInit_key]
    exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  have nSeed0 : NoBareRand16 interp ks g (kdfCk stA.cks).2 := (noBareRand16_kdfCk nCks0).2
  have nAkCk : NoBareRand16 interp ks g (encMsgKeys tr₂ stA 64 pq).cipherKey :=
    (noBareRand16_trMsgKeys nEncSalt nSeed0).1
  have nAkMk : NoBareRand16 interp ks g (encMsgKeys tr₂ stA 64 pq).macKey :=
    (noBareRand16_trMsgKeys nEncSalt nSeed0).2.1
  have nAkIv : NoBareRand16 interp ks g (encMsgKeys tr₂ stA 64 pq).iv :=
    (noBareRand16_trMsgKeys nEncSalt nSeed0).2.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (NoBareRand16.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  have nOut : NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) :=
    NoBareRand16.concat nWire nMac
  exact ⟨nEk, nCt, nRk0, nCk0, nPqr0, nMyIk, nPeerIk, nStARk, nrDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, nWire, nMac, nOut, nrPt⟩

private theorem noBareRand16_comparse_lits {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} :
    (∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true,
      NoBareRand16 interp ks g p) ∧
    (∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false,
      NoBareRand16 interp ks g p) ∧
    (∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n,
      NoBareRand16 interp ks g p) ∧
    (∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize u,
      NoBareRand16 interp ks g p) := by
  have hbool : ∀ b, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
      NoBareRand16 interp ks g p := by
    intro b p hp
    obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp; subst hp
    exact .lit ba
  have hnat : ∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n,
      NoBareRand16 interp ks g p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [slowNat_serialize_zero] at hp
      exact hbool false p hp
    | succ n ih =>
      intro p hp
      rw [slowNat_serialize_succ] at hp
      rcases List.mem_append.mp hp with hb | hn
      · exact hbool true p hb
      · exact ih p hn
  have hu32 : ∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize u,
      NoBareRand16 interp ks g p := by
    intro u p hp
    obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
    rw [hser, List.mem_singleton] at hp; subst hp
    exact .lit ba
  exact ⟨hbool true, hbool false, hnat, hu32⟩

private theorem noBareRand16_concatPrefixes {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, NoBareRand16 interp ks g p) → NoBareRand16 interp ks g tail →
      NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, tail, hps, ht => by
    rw [concatPrefixes_cons]
    exact NoBareRand16.concat (hps p List.mem_cons_self)
      (noBareRand16_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem noBareRand16_trStateProxyRoots_clean38 {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", canonicalStA tr₁⟩, ⟨"alice", encSt tr₂ (canonicalStA tr₁) 64⟩]
    (∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p) ∧
    (∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2) := by
  intro tr₁ tr₂ sts
  have hcore := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨_, _, _, nCk0, _, nMyIk, nPeerIk, nStARk, nDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, _, _, _, _⟩ := hcore
  obtain ⟨hbT, hbF, hnat, hu32⟩ := noBareRand16_comparse_lits (interp := interp) (ks := ks) (g := g)
  have nEmpty : NoBareRand16 interp ks g (_root_.Comparse.BytesLike.empty (Bytes := DY.Bytes)) :=
    .lit ByteArray.empty
  have nPk10 : NoBareRand16 interp ks g (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    NoBareRand16.dhPk (.rand 10 32 (by omega))
  have nTail : NoBareRand16 interp ks g
      (recvTailTerm (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.recvChain1 tr₁)) := by
    unfold recvTailTerm
    refine noBareRand16_concatPrefixes ?_ nEmpty
    intro p hp
    simp only [List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hu32 _ p h1
    · exact hnat _ p h2
  have nStr : ∀ s : String, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s,
      NoBareRand16 interp ks g p := by
    intro s p hp
    rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hn | rfl
    · exact hnat _ p hn
    · exact .lit _
  constructor
  · intro ls hls p hp
    rcases List.mem_cons.mp hls with rfl | hls'
    · unfold trStateProxyRoots at hp
      dsimp only [stateAnchorPair, canonicalStA, iniAliceStartState, List.getLast?] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, or_assoc] at hp
      rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
        rfl | rfl | rfl | rfl | rfl | rfl | h | h
      · exact hbT _ h
      · exact hbF _ h
      · exact nStr _ _ h
      · exact nStr _ _ h
      · exact nMyIk
      · exact nPeerIk
      · exact nStARk
      · exact nDhs
      · exact nCks0
      · exact hu32 _ _ h
      · exact hu32 _ _ h
      · exact nSid
      · exact hnat _ _ h
      · exact nSpqr0
      · exact nEmpty
      · exact nCk0
      · exact nTail
      · exact nPk10
      · exact nCk0
      · exact hu32 _ _ h
      · exact hnat _ _ h
    · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
      unfold trStateProxyRoots at hp
      dsimp only [stateAnchorPair, encSt, canonicalStA, iniAliceStartState, List.getLast?] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, or_assoc] at hp
      rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
        rfl | rfl | rfl | rfl | rfl | rfl | h | h
      · exact hbT _ h
      · exact hbF _ h
      · exact nStr _ _ h
      · exact nStr _ _ h
      · exact nMyIk
      · exact nPeerIk
      · exact nStARk
      · exact nDhs
      · exact nCks1
      · exact hu32 _ _ h
      · exact hu32 _ _ h
      · exact nSid
      · exact hnat _ _ h
      · exact nSpqr1
      · exact nEmpty
      · exact nCk0
      · exact nTail
      · exact nPk10
      · exact nCk0
      · exact hu32 _ _ h
      · exact hnat _ _ h
  · intro ls hls
    rcases List.mem_cons.mp hls with rfl | hls'
    · exact ⟨nCk0, nTail⟩
    · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
      exact ⟨nCk0, nTail⟩

private def checkHighBitRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input,
        parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) &&
    (p.signedPreKeyId == 1#32) &&
    (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) &&
    (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVar1Lit) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) &&
    (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (p.message == encOutVal38) &&
    (encOutVal38.length == sentWireInnerBytes.length + 8)
  | _, _ => false

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `Cheval26SmallSubgroupHighBitCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem ss_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf ssKgFilesA) (filesOf ssKgFilesB) = true := by
  rfl_kernel

private theorem ss_cliEvents_eq : cliEvents highBitWireBytes = trace := by
  rw [← recvMsg38_eq_ss_highBitWireBytes]
  exact cliEvents_eq

set_option maxRecDepth 400000 in
private theorem ss_events_compat :
    checkEventsCompat keygenSetup setup [CliEventKg.run ssEv0Kg, .run ssEv1Kg, .run ssEv2Kg] trace =
      true := by
  rw [← ss_cliEvents_eq]
  unfold cliEvents evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, highBitWireBytes_eq, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup ssEv0Kg ssEv1Kg = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_recv_check : checkHighBitRecv38Kg ssEv2Kg = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

set_option maxRecDepth 400000 in
private theorem ss_col_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++
         hbExtraCs)
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_col_check : checkNoCollision38Kg hbExtraCs keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts.noCandHs_hb, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  have h := ss_col_extra
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem not_leValue_pkEkVar1Lit_lt :
    decide (DY.X25519.leValue (pkEkVar1Lit.map BitVec.toNat) < DY.X25519.p25519) = false := by
  decide +kernel

/-- `Cheval26SmallSubgroupHighBitCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  have hrecv := ss_recv_check
  unfold checkHighBitRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire ssEv2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hpm⟩, hlenOut⟩ := hmatch
  obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
  have hcompat := keygenCompatLegacy_of_check ss_compat
  refine specHalfKeygen_of_preKey3Call hcompat sameSetupAsHB_hb ss_events_compat
    (cleanPrefix38EventsKg_of_check ss_pre_check) hRecvCmd hRecvHead hp
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.spec_half_real ?_
  intro interp hc hreal hBob hPinsSwap
  let tr₁ := setupTraceN keygenSetup
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg keygenSetup
  let S := realOpaqueSem interp
  let Ssw := swap16Sem interp keygenSetup
  let gsw := swap16Ghost g
  have hA : keygenSetup.alice = "alice" := hcompat.1
  have hB : keygenSetup.bob = "bob" := hcompat.2.1
  have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
  have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_hb.hopk]; rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed keygenSetup.coinsB := by
    simp [g, cleanGhost38Kg, KeygenSetup.fresh]
  have h16_in : (16, 64, keygenLrKyberSeed keygenSetup.coinsB) ∈ extraSetupLeavesKg keygenSetup := by
    simp [extraSetupLeavesKg, hnB]
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp keygenSetup
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
  obtain ⟨hnb_roots, hnb_anc⟩ :=
    noBareRand16_trStateProxyRoots_clean38 (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim ss_col_check
  have hsub : allDagCands38 ⊆ allDagCands38 ++ hbExtraCs := List.subset_append_left _ _
  let x₀ : PreKeyRepKg := ⟨DY.X25519.x25519TorsionVariant o.ek 1 0, o.ct, encOut tr₂ stA 64 45⟩
  have hx₀_ek_pack : x₀.ek =
      ({ key := o.ek, variation := 1, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack :=
    x25519TorsionVariant_dhPk_1_0 (randTerm tr₁.length 32)
  have hNB_x0Ek : NoBareRand16 interp keygenSetup g x₀.ek := by
    rw [hx₀_ek_pack]; exact .variant 1 0 hNBs.1
  have hNB_wire : NoBareRand16 interp keygenSetup g (encWire tr₂ stA 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNB_mac : NoBareRand16 interp keygenSetup g (encMac tr₂ stA 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNB_out : NoBareRand16 interp keygenSetup g (encOut tr₂ stA 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dPkEk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.1
  have dPkDhs := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncMac := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncOut := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dVarCanon := inDag_variant0 (v := 1) (inDag_mono hsub dPkEk) variantBytes_pkEkFast_eq
    (List.mem_append_right _ List.mem_cons_self)
  have dX0Ek := hx₀_ek_pack ▸ dVarCanon
  refine ⟨x₀, ?_, ?_⟩
  · -- Prove `x₀ ∈ preKeyRepresentationsOnKeygen`
    obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
    have hk_x0Ek : x₀.ek.AttackerKnows (runTraceN keygenSetup ssClean38) :=
      attackerKnows_torsionVariant 1 0 _ o.ek (x25519Key_dhPk_eq _) hk_ek
    have hγ_x0Ek : gamma interp S g x₀.ek = pkEkVar1Lit := by
      rw [gamma_swap16_eq h16 hNB_x0Ek]; exact dX0Ek.1
    have hγ_ct : gamma interp S g o.ct = compKyberCt0 := by
      rw [gamma_swap16_eq h16 hNBs.2.1]; exact (gamma_o_ek_ct_real hreal hPinsSwap).2
    have hγ_wire : gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes := by
      rw [gamma_swap16_eq h16 hNB_wire, h45]; exact hPinsSwap.hencWire
    have hγ_mac : gamma interp S g (encMac tr₂ stA 64 45) = encMacFast := by
      rw [gamma_swap16_eq h16 hNB_mac, h45]; exact dEncMac.1
    have hγ_out : gamma interp S g (encOut tr₂ stA 64 45) = encOutVal38 := by
      rw [gamma_swap16_eq h16 hNB_out, h45, dEncOut.1, encOutVal38_eq]
    have hOutSplit : encOutVal38 = sentWireInnerBytes ++ encMacFast := by
      rw [← hγ_out, encOut, gamma_concat, hγ_wire, hγ_mac]
    have hMacLen8 : encMacFast.length = 8 := by
      have hlen := congrArg List.length hOutSplit
      rw [hlenOut, List.length_append] at hlen
      omega
    have hpubA : pubBytes interp (keygenIkSec keygenSetup.coinsA) = pk0Val38 := by
      have hikA : keygenIkSec keygenSetup.coinsA = Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.hbAliceId :=
        hcompat.2.2.2.2.2.2.2.2.1.trans sameSetupAsHB_hb.haliceId
      rw [hikA]
      unfold pubBytes
      rw [interp_x25519Pub_real hreal hbAliceId_len32]
      exact pk0Val38_eq.symm
    have hγ_cip : gamma interp S g (encParsedMsg tr₂ stA 64 45).ciphertext = encCipFast := by
      have hNB_seed := (noBareRand16_kdfCk hNBs.2.2.2.2.2.2.2.2.2.1).2
      have hNB_salt : NoBareRand16 interp keygenSetup g (encSalt tr₂ stA 64 45) := by
        dsimp only [stA, canonicalStA]
        rw [h45, encSalt_iniAliceStartState_eq_spqrChainKey]
        exact .spqrChainKey hNBs.2.2.2.2.1 (.lit _) (.lit _)
      have hNB_cip : NoBareRand16 interp keygenSetup g (encParsedMsg tr₂ stA 64 45).ciphertext :=
        .sym ((noBareRand16_trMsgKeys hNB_salt hNB_seed).1)
          ((noBareRand16_trMsgKeys hNB_salt hNB_seed).2.2)
          hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [gamma_swap16_eq h16 hNB_cip]
      dsimp only [encParsedMsg]
      rw [h45]
      have dAkCk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dAkIv := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hk32 : (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey).length = 32 := by
        rw [dAkCk.1]; exact hmacSha256Fast_length _ _
      have hiv16 : 16 ≤ (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv).length := by
        rw [dAkIv.1]
        change 16 ≤ (hkdfBlock3Fast _ _).length
        unfold hkdfBlock3Fast; rw [forceListBV8_eq]
        have := hmacSha256Fast_length
          Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
          (hkdfBlock2Fast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
            whisperMsgKeysBytes ++ (whisperMsgKeysBytes ++ [3#8]))
        omega
      change gamma interp Ssw gsw
        (DY.SymEnc.symEnc (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey
          (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv (randTerm tr₂.length 32)) = _
      rw [gamma_symEnc_real Ssw gsw hreal hk32 hiv16, dAkCk.1, dAkIv.1, hPinsSwap.hpt]; rfl
    have hγ_rk : gamma interp S g (encParsedMsg tr₂ stA 64 45).ratchetKey = pkDhsFast := by
      dsimp only [encParsedMsg]
      rw [gamma_swap16_eq h16 (NoBareRand16.dhPk hNBs.2.2.2.2.2.2.2.2.1)]
      exact dPkDhs.1
    have hγ_pq : gamma interp S g (encParsedMsg tr₂ stA 64 45).pqRatchet =
        spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
      have hNB_pq : NoBareRand16 interp keygenSetup g (encParsedMsg tr₂ stA 64 45).pqRatchet :=
        .spqrSendMsg hNBs.2.2.2.2.2.2.2.2.2.2.2.1 (.rand _ 64 (by omega))
      rw [gamma_swap16_eq h16 hNB_pq]
      have hspqr0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hfuel : spqrSendFuelOk defaultKyberFuel (gamma interp Ssw gsw stA.spqr)
          (gamma interp Ssw gsw (randTerm (tr₂.length + 1) 64)) = true := by
        rw [hspqr0, hPinsSwap.hcoins]; exact spqr0_cB_fuelOk
      have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp gsw hSpqrSwap hfuel)
      dsimp only [opaqueNode, gsw, tr₂, tr₁] at hsm
      rw [← gamma, ← gamma, ← gamma, hspqr0, hPinsSwap.hcoins] at hsm
      exact hsm
    refine ⟨hk_x0Ek, hk_ct, hk_encOut, ?_, p, hp, encParsedMsg tr₂ stA 64 45,
      parseTrSignalMsg_encOut tr₂ stA 64 45, ?_, ?_, spqrHeadedKg_trunc8 _, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨p, hp, hbk.trans (congrArg ecKey hγ_x0Ek.symm),
        hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
        hpm.trans hγ_out.symm, hver, hspkId,
        ⟨1#32, hkpkId, by decide, by change 1 ≤ keygenSetup.nB + 1; omega⟩,
        hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
    · rw [hpm, hOutSplit, List.length_append, hMacLen8, Nat.add_sub_cancel, List.take_left' rfl]
      exact hγ_wire
    · rw [hpm, hOutSplit, List.length_append, hMacLen8, Nat.add_sub_cancel, List.drop_left' rfl]
      exact hγ_mac
    · rw [hγ_cip, hct_i, hq_ct]
    · rw [hγ_rk, hrk_i, hq_rk]
    · rw [hγ_pq, hpq_i, hq_pq]
    · rw [hcnt_i, hq_cnt]; rfl
    · rw [hver_i, hq_ver]; rfl
  · -- Refute `BobSessionStartCollidesOrImplicitRejectsOnKeygen` (note `bobTrialsKeygen = []`!)
    rintro (hkm | hbody)
    · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
        rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
      exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkpkId rfl
        (hBob.hkemPk.trans sameSetupAsHB_hb.hkyberPk)
        (hBob.hkyberSk.trans sameSetupAsHB_hb.hkyberSk) hge0 hkm
    · dsimp only [x₀] at hbody
      have hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg (encOut tr₂ stA 64 45) =
          some (encParsedMsg tr₂ stA 64 45) := parseTrSignalMsg_encOut tr₂ stA 64 45
      rw [hparse] at hbody
      dsimp only at hbody
      have hbt_nil : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ssClean38) p x₀
          (encParsedMsg tr₂ stA 64 45) = [] := by
        unfold bobTrialsKeygen
        rw [hopk, hkpkId]
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by
          unfold bobPqskTerm?; simp
        dsimp only [Option.bind]
        rw [hpqsk1]
        dsimp only
        rw [hbk, show (ecKey pkEkVar1Lit).drop 1 = pkEkVar1Lit from rfl, not_leValue_pkEkVar1Lit_lt]
        rfl
      rw [hbt_nil] at hbody
      rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        have hv0 := stepView_step0Clean38 hA hB hnA hnB
        have hv1 := stepView_step1Clean38 hA hB hnA hnB
        let recvE0 : VisEntry :=
          { kind := .recv
            terms := [DY.DiffieHellman.dhPk (randTerm 10 32),
              DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
                (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
              DY.PQKem.kemPk (randTerm 16 64),
              DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
                (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))]
            layout := .bundle
            anchor := none }
        have hsends_eq : ((visClean38 tr₁).filter (·.kind == .send)).flatMap (·.terms) =
            [o.ek, o.ct, encOut tr₂ stA 64 45] := by
          unfold visClean38
          rw [hv0, hv1, List.filter_append]
          have hf0 : ((recvE0 ::
              (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
                [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
              (·.kind == .send)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · decide
            · rcases List.mem_append.mp hv' with hv1' | hv2'
              · rcases List.mem_cons.mp hv1' with rfl | hkc
                · decide
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc; simp
              · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
          change ((recvE0 :: _).filter (·.kind == .send) ++ _).flatMap _ = _
          rw [hf0, List.nil_append]; rfl
        have hpts_eq : plaintextTermsKg (visClean38 tr₁) = [randTerm tr₂.length 32] := by
          unfold plaintextTermsKg visClean38
          rw [hv0, hv1, List.filter_append]
          have hf0 : ((recvE0 ::
              (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
                [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
              (·.kind == .pt)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · decide
            · rcases List.mem_append.mp hv' with hv1' | hv2'
              · rcases List.mem_cons.mp hv1' with rfl | hkc
                · decide
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc; simp
              · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
          change ((recvE0 :: _).filter (·.kind == .pt) ++ _).flatMap _ = _
          rw [hf0, List.nil_append, hlen2]; rfl
        have hProxyAll := listCovers_proxyRoots38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
        have hProxySub : ListCovers ([randTerm tr₂.length 32] ++ [])
            (shapeFn38 interp Ssw gsw tr₁ tr₂ 64) allDagCands38
            (([o.ek, o.ct, encOut tr₂ stA 64 45] ++
              ([⟨"alice", stA⟩, ⟨"alice", encSt tr₂ stA 64⟩] :
                List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
              [randTerm tr₂.length 32]).flatMap fun t => (gamma' interp Ssw gsw t).memo) := by
          intro entry hentry
          obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp hentry
          refine hProxyAll entry (List.mem_flatMap.mpr ⟨t, ?_, hmt⟩)
          rcases List.mem_append.mp ht with ht12 | ht3
          · rcases List.mem_append.mp ht12 with ht1 | ht2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1
              rcases ht1 with rfl | rfl | rfl
              · dsimp only [proxyRoots38, o, tr₁]; simp
              · dsimp only [proxyRoots38, o, tr₁]; simp
              · rw [h45]; dsimp only [proxyRoots38, stA, tr₁, tr₂]; simp
            · obtain ⟨ls, hls, hpls⟩ := List.mem_flatMap.mp ht2
              exact trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ 64 hls t hpls
          · rw [List.mem_singleton] at ht3; subst ht3
            dsimp only [proxyRoots38, tr₁, tr₂]; simp
        have hCov_new : ∀ t ∈ [x₀.ek, o.ct, encOut tr₂ stA 64 45],
            ListCovers [randTerm tr₂.length 32] (shapeFn38 interp Ssw gsw tr₁ tr₂ 64)
              (allDagCands38 ++ hbExtraCs) (gamma' interp Ssw gsw t).memo := by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact dX0Ek.2
          · exact listCovers_mono hsub dKct.2
          · rw [h45]; exact listCovers_mono hsub dEncOut.2
        refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := [])
          h16 h16_in (storedStatesN_clean38 hA hB hnA hnB) hsends_eq hpts_eq
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact hNB_x0Ek
            · exact hNBs.2.1
            · exact hNB_out)
          (by simpa using listCovers_flatMap_of_forall hCov_new)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact hNBs.1
            · exact hNBs.2.1
            · exact hNB_out)
          (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
          hnb_roots hnb_anc ?_ hProxySub
          (anchors_mem_anchorSfxs38 hc hreal hSpqrSwap hPinsSwap) hb_nc hextra hmemo
        intro i ls hget
        rcases pqxdhState_clean38_cases hA hB hnA hnB i ls hget with
          rfl | rfl | rfl | rfl | rfl | rfl
        · refine Or.inl ⟨.rand 0 32 (by omega), fun entry hentry =>
            hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
        · refine Or.inl ⟨.rand 5 32 (by omega), fun entry hentry =>
            hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
        · refine Or.inl ⟨.rand 10 32 (by omega), fun entry hentry =>
            hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
        · refine Or.inr ⟨Or.inr rfl, 16, 64, by decide, rfl, h16 ▸ h16_in⟩
        · refine Or.inr ⟨Or.inl rfl, 22, 32, by decide, rfl, ?_⟩
          have h22 : g.σ 22 32 = keygenSpkSec keygenSetup.coinsA := by
            simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
          rw [h22]; simp [extraSetupLeavesKg, hnB]
        · refine Or.inr ⟨Or.inl rfl, 28, 64, by decide, rfl, ?_⟩
          have h28 : g.σ 28 64 = keygenLrKyberSeed keygenSetup.coinsA := by
            simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
          rw [h28]; simp [extraSetupLeavesKg, hnB]
      · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Nodes
