/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Proofs.Binary.ZeroBaseKeyPqxdh.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRI0Census
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Memo
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Top
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`ZeroBaseKeyPqxdhCli` witness `traceKg` under `synthetic-zero-base-key-pqxdh`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Nodes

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
  (Ghost VisEntry ecKey eventIdx gamma gamma' isAliceDone kyberCoinEntries kyberKey litOf
   opaqueNode pubBytes randTerm rngEntry)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen KeygenSetup PreKeyRepKg bobPqskTerm? bobTrialsKeygen keygenIkSec
   keygenLrKyberSeed keygenSpkSec plaintextTermsKg realOpaqueSem runTraceN setupTraceN spqrHeadedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Files (zbkKgFilesA zbkKgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice (iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner (gamma_trWire_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRI0Census (zeroDh)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encMsgKeys encPqMsg spqrSend_spqrInit_key)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_litOf_eq gamma_randTerm_nz interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry ListCovers listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (InDag SameSetupAsHB allDagCands38 anchorSfxs38 anchors_mem_anchorSfxs38 buildDagAndAnchor38Fast
   buildDagAndAnchor38Fast_eq cBBytes canonicalOut canonicalStA gamma_o_ek_ct_real hbAliceId
   inDag_concat inDag_core38 inDag_litOf inDag_mono inDag_trWireKnown listCovers_flatMap_of_forall
   listCovers_proxyRoots38 pkDhsFast proxyRoots38 shapeFn38 spqr0Fast spqr0_cB_fuelOk
   trStateProxyRoots_sub_proxyRoots38)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma'_spqrSendMsg_real spqrSendFuelOk spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (zbkExtraCands zbkExtraCands_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
  (cliEventsZbk cliEventsZbk_eq ctZbk16 drop_sub_eight_append evRecvZbk macZbk8 msg38_zbk_eq_fast)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo
  (attackerKnows_xZbkMsg macZbk8_len msgZbk parseTrSignalMsg_xZbkMsg take_sub_eight_append
   trWireBytes_zbkVariation wireZbk wireZbkBytes wireZbkBytesOf xZbkMsg)
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil slowNat_serialize_succ
   slowNat_serialize_zero slowString_serialize_eq uint32_serialize_singleton view_pack_none)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   cleanGhost38Kg cleanPrefix38EventsKg_of_check keygenCompatLegacy_of_check pk0Val38
   specHalfKeygen_of_preKey3Call ssClean38 step0Clean38 step1Clean38 visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (cmdEq cmdEq_eq_true_iff)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq noBareRand16_agree_dhPk
   noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk noBareRand16_litOf
   noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf noBareRand16_serializedIk noBareRand16_trMsgKeys
   not_kyberMismatchOnKeygen_compKyberRow0 not_memoCollisionOnKeygen_of_candHsBool_swap16
   realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (hbAliceId_len32 pk0Val38_eq sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 pqxdhState_clean38_cases setupTraceN_length_34 step1Clean38_ok_and_next
   stepView_step0Clean38 stepView_step1Clean38 storedStatesN_clean38)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def zbkEv0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent

private def zbkEv1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent

private def zbkEv2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run zbkEv0Kg, .run zbkEv1Kg, .run zbkEv2Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_zbk : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

private theorem spqrHeadedKg_litOf (bs : HwBytes) : spqrHeadedKg (litOf bs) = false := by
  unfold spqrHeadedKg litOf
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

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

private def checkZbkRecv38Kg (evRecvKg : RunEvent) : Bool :=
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
    (p.baseKey.take 33 == ecKey zeroDh) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == ctZbk16) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == 0) &&
    (p.inner.messageVersion == 4) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (wireZbkBytesOf q₀.inner.senderRatchetKey.bytes.toList q₀.inner.pqRatchet == wireZbkBytes) &&
    (p.message == wireZbkBytes ++ macZbk8)
  | _, _ => false

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `ZeroBaseKeyPqxdhCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem zbk_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_events_compat :
    checkEventsCompat keygenSetup setup [CliEventKg.run zbkEv0Kg, .run zbkEv1Kg, .run zbkEv2Kg] trace =
      true := by
  rw [← cliEventsZbk_eq]
  unfold cliEventsZbk evInit evSend evRecvZbk
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, msg38_zbk_eq_fast, rngMsg39_eq_ssC2Coins]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup zbkEv0Kg zbkEv1Kg = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_recv_check : checkZbkRecv38Kg zbkEv2Kg = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

set_option maxRecDepth 400000 in
private theorem zbk_col_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.coreSingleCands38Lit ++
          Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.tailDagCands38Lit) ++
         Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.zbkExtraCandsLit)
        (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.anchorSfxs38Of
          Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA.ck0Lit)
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_col_check : checkNoCollision38Kg zbkExtraCands keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨(Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.noCandCollision38Bool_eq
    zbkExtraCands).symm.trans
    Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision.zbk_noCandCollision, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.anchorSfxs38_eq,
      zbkExtraCands_eq]
  have h := zbk_col_extra
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

private theorem isLowOrderKey_zeroDh :
    DY.X25519.isLowOrderKey (zeroDh.map BitVec.toNat) = true := by
  decide

/-- `ZeroBaseKeyPqxdhCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  have hrecv := zbk_recv_check
  unfold checkZbkRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire zbkEv2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hwire_of⟩, hpm⟩ := hmatch
  obtain ⟨_, hq_rk, _, _, hq_pq⟩ := sentWireFast_inner_eq hq₀
  have hcompat := keygenCompatLegacy_of_check zbk_compat
  refine specHalfKeygen_of_preKey3Call hcompat sameSetupAsHB_zbk zbk_events_compat
    (cleanPrefix38EventsKg_of_check zbk_pre_check) hRecvCmd hRecvHead hp
    Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Top.spec_half_real ?_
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
  have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_zbk.hopk]; rfl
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
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim zbk_col_check
  have hsub_dag : allDagCands38 ⊆ allDagCands38 ++ zbkExtraCands := List.subset_append_left _ _
  have hsub_ext : zbkExtraCands ⊆ allDagCands38 ++ zbkExtraCands := List.subset_append_right _ _
  let x₀ : PreKeyRepKg := ⟨litOf zeroDh, o.ct, xZbkMsg tr₂ stA 64⟩
  have hNB_pq : NoBareRand16 interp keygenSetup g (encPqMsg tr₂ stA 64) :=
    .spqrSendMsg hNBs.2.2.2.2.2.2.2.2.2.2.2.1 (.rand _ 64 (by omega))
  have hNB_wireZbk : NoBareRand16 interp keygenSetup g (wireZbk tr₂ stA 64) :=
    .trWire _ _ _ _ (NoBareRand16.dhPk hNBs.2.2.2.2.2.2.2.2.1) (noBareRand16_litOf ctZbk16) hNB_pq
  have hNB_xZbkMsg : NoBareRand16 interp keygenSetup g (xZbkMsg tr₂ stA 64) :=
    NoBareRand16.concat hNB_wireZbk (noBareRand16_litOf macZbk8)
  have dPkDhs := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcovPqMsg0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hγ_rk : gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = pkDhsFast := by
    rw [gamma_swap16_eq h16 (NoBareRand16.dhPk hNBs.2.2.2.2.2.2.2.2.1)]
    exact dPkDhs.1
  have hγ_pq : gamma interp S g (encPqMsg tr₂ stA 64) =
      spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
    rw [gamma_swap16_eq h16 hNB_pq]
    have hspqr0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hfuel : spqrSendFuelOk defaultKyberFuel (gamma interp Ssw gsw stA.spqr)
        (gamma interp Ssw gsw (randTerm (tr₂.length + 1) 64)) = true := by
      rw [hspqr0, hPinsSwap.hcoins]; exact spqr0_cB_fuelOk
    have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp gsw hSpqrSwap hfuel)
    dsimp only [opaqueNode, gsw, tr₂, tr₁] at hsm
    rw [← gamma, ← gamma, ← gamma, hspqr0, hPinsSwap.hcoins] at hsm
    exact hsm
  have hγ_wireZbk : gamma interp S g (wireZbk tr₂ stA 64) = wireZbkBytes := by
    unfold wireZbk
    rw [gamma_trWire_eq, trWireBytes_zbkVariation, hγ_rk, gamma_litOf_eq, hγ_pq, ← hq_rk, ← hq_pq]
    exact hwire_of
  have hγ_wireZbk_sw : gamma interp Ssw gsw (wireZbk tr₂ stA 64) = wireZbkBytes := by
    rw [← gamma_swap16_eq h16 hNB_wireZbk]; exact hγ_wireZbk
  refine ⟨x₀, ?_, ?_⟩
  · -- Prove `x₀ ∈ preKeyRepresentationsOnKeygen`
    obtain ⟨_, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
    have hγ_ct : gamma interp S g o.ct = compKyberCt0 := by
      rw [gamma_swap16_eq h16 hNBs.2.1]; exact (gamma_o_ek_ct_real hreal hPinsSwap).2
    have hγ_xZbkMsg : gamma interp S g (xZbkMsg tr₂ stA 64) = wireZbkBytes ++ macZbk8 := by
      unfold xZbkMsg; rw [gamma_concat, hγ_wireZbk, gamma_litOf_eq]
    have hpubA : pubBytes interp (keygenIkSec keygenSetup.coinsA) = pk0Val38 := by
      have hikA : keygenIkSec keygenSetup.coinsA = hbAliceId :=
        hcompat.2.2.2.2.2.2.2.2.1.trans sameSetupAsHB_zbk.haliceId
      rw [hikA]
      unfold pubBytes
      rw [interp_x25519Pub_real hreal hbAliceId_len32]
      exact pk0Val38_eq.symm
    refine ⟨knows_litOf zeroDh _, hk_ct, attackerKnows_xZbkMsg hk_encOut, ?_, p, hp,
      msgZbk tr₂ stA 64, parseTrSignalMsg_xZbkMsg tr₂ stA 64, ?_, ?_, spqrHeadedKg_litOf macZbk8,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨p, hp, hbk.trans (congrArg ecKey (gamma_litOf_eq interp S g zeroDh).symm),
        hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
        hpm.trans hγ_xZbkMsg.symm, hver, hspkId,
        ⟨1#32, hkpkId, by decide, by change 1 ≤ keygenSetup.nB + 1; omega⟩,
        hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
    · rw [hpm, take_sub_eight_append macZbk8_len]; exact hγ_wireZbk
    · rw [hpm, drop_sub_eight_append macZbk8_len]; exact gamma_litOf_eq interp S g macZbk8
    · change gamma interp S g (litOf ctZbk16) = _; rw [gamma_litOf_eq, hct_i]
    · change gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = _; rw [hrk_i, hγ_rk, hq_rk]
    · change gamma interp S g (encPqMsg tr₂ stA 64) = _; rw [hpq_i, hγ_pq, hq_pq]
    · change (0 : UInt32).toNat = p.inner.counter.toNat; rw [hcnt_i]; rfl
    · change (4 : UInt8).toNat = p.inner.messageVersion.toNat; rw [hver_i]; rfl
  · -- Refute `BobSessionStartCollidesOrImplicitRejectsOnKeygen` (note `bobTrialsKeygen = []`!)
    rintro (hkm | hbody)
    · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
        rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
      exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkpkId rfl
        (hBob.hkemPk.trans sameSetupAsHB_zbk.hkyberPk)
        (hBob.hkyberSk.trans sameSetupAsHB_zbk.hkyberSk) hge0 hkm
    · dsimp only [x₀] at hbody
      rw [parseTrSignalMsg_xZbkMsg tr₂ stA 64] at hbody
      dsimp only at hbody
      have hbt_nil : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ssClean38) p x₀
          (msgZbk tr₂ stA 64) = [] := by
        unfold bobTrialsKeygen
        rw [hopk, hkpkId]
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by
          unfold bobPqskTerm?; simp
        dsimp only [Option.bind]
        rw [hpqsk1]
        dsimp only
        rw [hbk, show (ecKey zeroDh).drop 1 = zeroDh from rfl, isLowOrderKey_zeroDh]
        simp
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
        have hCov_new : ∀ t ∈ [litOf zeroDh, o.ct, xZbkMsg tr₂ stA 64],
            ListCovers ([randTerm tr₂.length 32] ++ []) (shapeFn38 interp Ssw gsw tr₁ tr₂ 64)
              (allDagCands38 ++ zbkExtraCands) (gamma' interp Ssw gsw t).memo := by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact (inDag_litOf (hsub_ext List.mem_cons_self)).2
          · exact listCovers_mono hsub_dag dKct.2
          · have dRk := inDag_mono hsub_dag dPkDhs
            have dPq : InDag interp Ssw gsw ([randTerm tr₂.length 32] ++ [])
                (shapeFn38 interp Ssw gsw tr₁ tr₂ 64) (allDagCands38 ++ zbkExtraCands)
                (encPqMsg tr₂ stA 64) (gamma interp Ssw gsw (encPqMsg tr₂ stA 64)) :=
              ⟨rfl, listCovers_mono hsub_dag hcovPqMsg0⟩
            have dWire := inDag_trWireKnown hγ_wireZbk_sw dRk
              (inDag_litOf (hsub_ext (List.mem_cons_of_mem _ List.mem_cons_self)))
              dPq
              (hsub_ext (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            exact (inDag_concat dWire
              (inDag_litOf (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              rfl
              (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
        refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := [])
          h16 h16_in (storedStatesN_clean38 hA hB hnA hnB) hsends_eq hpts_eq
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact noBareRand16_litOf zeroDh
            · exact hNBs.2.1
            · exact hNB_xZbkMsg)
          (listCovers_flatMap_of_forall hCov_new)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact hNBs.1
            · exact hNBs.2.1
            · rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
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

end Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Nodes
