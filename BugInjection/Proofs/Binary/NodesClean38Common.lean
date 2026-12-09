/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import DyLeanLemmas.DY.EquationalTheory.Concat

/-!
# Shared Clean-38 / PreKey3Call / Swap16 Disproof Engine (`NodesClean38Common.lean`)

Factors duplicated Clean-38 `NoBareRand16`, `gamma_clean38_encMsg_fields`,
`not_memoCollisionOnKeygen_clean38_swap16`, and `not_nextEventCollidesKeygen_honestRecv38`
machinery across `SmallSubgroup`, `ZeroBaseKeyPqxdh`, `N03`, `N05`, `N22`, and `N39`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Binary.NodesClean38Common

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet (TRSignalMsg TRState kdfCk messageVersion parseTrSignalMsg trHonestWireMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost Step VisEntry ecKey eventIdx gamma gamma' isAliceDone kyberCoinEntries kyberKey opaqueNode
   pubBytes randTerm rngEntry)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg ExternContractsHoldKeygen KeygenBoot KeygenSetup KeygenSetupWF MemoCollisionOnKeygen
   NextEventCollidesKeygen PreKeyRepKg RealPrimsMatchKg activeBobBaseKeyKg keygenIkSec
   keygenLrKyberSeed keygenSpkSec nextBobBaseKeyKg plaintextTermsKg realOpaqueSem runTraceN
   setupTraceN spqrHeadedKg)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice (iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner (encParsedMsg)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encCiphertext encMsgKeys encPqMsg encSalt_iniAliceStartState_eq_spqrChainKey spqrSend_spqrInit_key)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_symEnc_real hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (RealCoins38 SameSetupAsHB allDagCands38 anchorSfxs38 anchors_mem_anchorSfxs38
   buildDagAndAnchor38Fast_eq cBBytes canonicalOut canonicalStA encCipFast encMacFast
   gamma_o_ek_ct_real hbAliceId inDag_core38 listCovers_flatMap_of_forall listCovers_proxyRoots38
   pkDhsFast proxyRoots38 recvChain1 sentWireInnerBytes shapeFn38 spqr0Fast spqr0_cB_fuelOk
   trStateProxyRoots_sub_proxyRoots38 whisperMsgKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma'_spqrSendMsg_real spqrSendFuelOk spqrSendMsgFast)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil slowNat_serialize_succ
   slowNat_serialize_zero slowString_serialize_eq trunc8Length_eq_8 uint32_serialize_singleton
   view_pack_none x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkNoCollision38Kg cleanGhost38Kg encOutVal38 pk0Val38 ssClean38 step0Clean38 step1Clean38
   visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy cmdEq cmdEq_eq_true_iff extractBobPub_of_partyPublicMatches)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq noBareRand16_agree_dhPk
   noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk noBareRand16_pqxdhIkm
   noBareRand16_pqxdhKdf noBareRand16_serializedIk noBareRand16_trMsgKeys
   not_memoCollisionOnKeygen_of_candHsBool_swap16 realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (CleanPrefix38EventsKg cleanPrefix38Kg_explains not_bobStartCollidesKeygen_clean38_of_encWire
   realCoins38_swap16_clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38_eq hbAliceId_len32 pk0Val38_eq pkEkVal38 pkEkVal38_eq sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 pqxdhState_clean38_cases setupTraceN_length_34 step1Clean38_ok_and_next
   stepView_step0Clean38 stepView_step1Clean38 storedStatesN_clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (not_nextEventCollidesKeygen_prekey_start)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (length_kdfExtract length_trunc8)

theorem hmacSha256Fast_length (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq, Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

theorem pubBytes_eq_x25519PubBytesFast {interp : ExternInterpretation} {sk : HwBytes}
    (hreal : RealPrimsMatch interp) (hlen : sk.length = 32) :
    pubBytes interp sk = Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast sk :=
  interp_x25519Pub_real hreal hlen

theorem spqrHeadedKg_trunc8 (x : Bytes) : spqrHeadedKg (DY.Trunc.trunc8 x) = false := by
  change spqrHeadedKg (({ input := x } : DY.Trunc.Trunc8.SubF Bytes).pack) = false
  unfold spqrHeadedKg
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

theorem encMacFast_len8 : encMacFast.length = 8 := by
  unfold encMacFast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encHmacFast
  rw [List.length_take, hmacSha256Fast_length]; decide

theorem extraLeavesDisjointBool_dup_left {cs extraCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h : extraLeavesDisjointBool (cs ++ extraCs) anchorSfxs extraLeaves = true) :
    extraLeavesDisjointBool (cs ++ (cs ++ extraCs)) anchorSfxs extraLeaves = true := by
  unfold extraLeavesDisjointBool at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, ?_⟩
  · rw [List.all_eq_true] at h1 ⊢
    intro e he; have h1e := List.all_eq_true.mp (h1 e he)
    rw [List.all_eq_true]; intro c hc
    exact (List.mem_append.mp hc).elim (fun h => h1e c (List.mem_append_left _ h)) (h1e c)
  · rw [List.all_eq_true] at h5 ⊢
    intro c hc
    exact (List.mem_append.mp hc).elim (fun h => h5 c (List.mem_append_left _ h)) (h5 c)

theorem checkNoCollision38Kg_elim {extraCs : List CandEntry} {ks : KeygenSetup}
    (h : checkNoCollision38Kg extraCs ks = true) :
    noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true ∧
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ extraCs))
      anchorSfxs38 (extraSetupLeavesKg ks) = true := by
  unfold checkNoCollision38Kg at h
  rw [buildDagAndAnchor38Fast_eq] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, extraLeavesDisjointBool_dup_left h.2⟩

private theorem mem_trieBucket_insert_mono {α : Type} :
    ∀ (t : Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.Trie α) (h k : Nat) (x y : α),
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket t k →
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket
        (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert t h x) k
  | .leaf _, _, _, _, _, hy => List.mem_cons_of_mem _ hy
  | .branch lo hi, h, k, x, y, hy => by
    cases hbit : Nat.beq (h % 2) 0 <;> cases kbit : Nat.beq (k % 2) 0 <;>
      simp only [Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert,
        Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket, hbit, kbit,
        Bool.false_eq_true, ↓reduceIte] at hy ⊢
    · exact mem_trieBucket_insert_mono hi (h / 2) (k / 2) x y hy
    · exact hy
    · exact hy
    · exact mem_trieBucket_insert_mono lo (h / 2) (k / 2) x y hy

private theorem mem_trieBucket_foldl_mono {α : Type} (keyFn : α → Nat) :
    ∀ (xs : List α) (mt : Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.Trie α)
      (k : Nat) {c : α},
      c ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket mt k →
      c ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket
        (xs.foldl (fun acc x => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert acc (keyFn x) x) mt) k
  | [], _, _, _, hc => hc
  | x :: xs, mt, k, _, hc =>
    mem_trieBucket_foldl_mono keyFn xs _ k (mem_trieBucket_insert_mono mt (keyFn x) k x _ hc)

theorem noCandCollisionHsBool_prefix_nil
    {base extra proxyCs : List CandEntry} {sfxs : List HwBytes}
    (h : noCandCollisionHsBool (base ++ extra) proxyCs sfxs = true) :
    noCandCollisionHsBool (base ++ []) proxyCs sfxs = true := by
  unfold noCandCollisionHsBool at h ⊢
  simp only [Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.withForcedList_eq,
    Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.forceTrieOnce_eq,
    List.reverse_nil, List.nil_append, List.append_nil, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c₁ hc₁ => h1 c₁ (List.mem_append_left _ hc₁), fun c₁ hc₁ c₂ hc₂ => ?_⟩
  have hfold : (proxyCs ++ (base ++ extra)).foldl
      (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
        (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
      (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.emptyTrie 8) =
      extra.foldl
        (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
          (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
        ((proxyCs ++ base).foldl
          (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
            (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
          (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.emptyTrie 8)) := by
    rw [← List.append_assoc, List.foldl_append]
  have hc₂' := mem_trieBucket_foldl_mono
    (fun c => Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes)
    extra _ (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c₁.bytes) hc₂
  rw [← hfold] at hc₂'
  exact h2 c₁ (List.mem_append_left _ hc₁) c₂ hc₂'

theorem x25519TorsionVariant_dhPk_1_0 (s : Bytes) :
    DY.X25519.x25519TorsionVariant (DY.DiffieHellman.dhPk s) 1 0 =
      ({ key := DY.DiffieHellman.dhPk s, variation := 1, torsion := 0 } :
        DY.X25519.Variant.SubF Bytes).pack := by
  unfold DY.X25519.x25519TorsionVariant
  have h1 : ¬ ((1 : Fin 4) = 0) := by decide
  simp only [h1, false_and, ↓reduceIte, x25519Key_dhPk_eq]

theorem noBareRand16_clean38_core {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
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
  have nIkm := noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
    (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk)
    (fun _ h => nomatch h) nSs
  have nRk0 : NoBareRand16 interp ks g o.keys.rk := (noBareRand16_pqxdhKdf nIkm).1
  have nCk0 : NoBareRand16 interp ks g o.keys.ck := (noBareRand16_pqxdhKdf nIkm).2.1
  have nPqr0 : NoBareRand16 interp ks g o.keys.pqr := (noBareRand16_pqxdhKdf nIkm).2.2
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk := noBareRand16_serializedIk (.dhPk nr5)
  have nDh4 := noBareRand16_agree_dhPk nr10 nrDhs
  have nStARk : NoBareRand16 interp ks g stA.rk := (noBareRand16_kdfRk nRk0 nDh4).1
  have nCks0 : NoBareRand16 interp ks g stA.cks := (noBareRand16_kdfRk nRk0 nDh4).2
  have nSid : NoBareRand16 interp ks g stA.sid := .concat (.dhPk nrDhs) nRk0
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nPqr0 (.lit _)
  have nCks1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).cks := (noBareRand16_kdfCk nCks0).1
  have nSpqr1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr := .spqrSendState nSpqr0 nrC
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    rw [encSalt_self]
    change NoBareRand16 interp ks g (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr _) _).2.1
    rw [spqrSend_spqrInit_key]; exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  have nSeed0 : NoBareRand16 interp ks g (kdfCk stA.cks).2 := (noBareRand16_kdfCk nCks0).2
  have nAkCk := (noBareRand16_trMsgKeys nEncSalt nSeed0).1
  have nAkMk := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.1
  have nAkIv := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  have nOut : NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) := .concat nWire nMac
  exact ⟨nEk, nCt, nRk0, nCk0, nPqr0, nMyIk, nPeerIk, nStARk, nrDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, nWire, nMac, nOut, nrPt⟩

theorem noBareRand16_comparse_lits {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost} :
    (∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true,
      NoBareRand16 interp ks g p) ∧
    (∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false,
      NoBareRand16 interp ks g p) ∧
    (∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n,
      NoBareRand16 interp ks g p) ∧
    (∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize u,
      NoBareRand16 interp ks g p) := by
  have hbool : ∀ b, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      NoBareRand16 interp ks g p := by
    intro b p hp; obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp; subst hp; exact .lit ba
  have hnat : ∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n,
      NoBareRand16 interp ks g p := by
    intro n; induction n with
    | zero => intro p hp; rw [slowNat_serialize_zero] at hp; exact hbool false p hp
    | succ n ih =>
      intro p hp; rw [slowNat_serialize_succ] at hp
      exact (List.mem_append.mp hp).elim (hbool true p) (ih p)
  have hu32 : ∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize u,
      NoBareRand16 interp ks g p := by
    intro u p hp; obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
    rw [hser, List.mem_singleton] at hp; subst hp; exact .lit ba
  exact ⟨hbool true, hbool false, hnat, hu32⟩

theorem noBareRand16_concatPrefixes {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost} :
    ∀ {ps : List Bytes} {tail : Bytes},
      (∀ p ∈ ps, NoBareRand16 interp ks g p) → NoBareRand16 interp ks g tail →
      NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [concatPrefixes_cons]
    exact .concat (hps p List.mem_cons_self)
      (noBareRand16_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

theorem noBareRand16_trStateProxyRoots_clean38 {interp : ExternInterpretation}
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
  obtain ⟨_, _, _, nCk0, _, nMyIk, nPeerIk, nStARk, nDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, _, _, _, _⟩ := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hbT, hbF, hnat, hu32⟩ := noBareRand16_comparse_lits (interp := interp) (ks := ks) (g := g)
  have nEmpty : NoBareRand16 interp ks g (_root_.Comparse.BytesLike.empty (Bytes := Bytes)) :=
    .lit ByteArray.empty
  have nPk10 : NoBareRand16 interp ks g (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    .dhPk (.rand 10 32 (by omega))
  have nTail : NoBareRand16 interp ks g (recvTailTerm (recvChain1 tr₁)) := by
    unfold recvTailTerm
    refine noBareRand16_concatPrefixes (fun p hp => ?_) nEmpty
    exact (List.mem_append.mp hp).elim (hu32 _ p) (hnat _ p)
  have nStr : ∀ s : String, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s,
      NoBareRand16 interp ks g p := by
    intro s p hp; rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hn | rfl
    · exact hnat _ p hn
    · exact .lit _
  have hst_one : ∀ (st : TRState),
      st.myIk = (canonicalStA tr₁).myIk → st.peerIk = (canonicalStA tr₁).peerIk →
      st.rk = (canonicalStA tr₁).rk → st.dhs = (canonicalStA tr₁).dhs →
      st.sid = (canonicalStA tr₁).sid → st.recv = [recvChain1 tr₁] →
      NoBareRand16 interp ks g st.cks → NoBareRand16 interp ks g st.spqr →
      ∀ p ∈ trStateProxyRoots ⟨"alice", st⟩, NoBareRand16 interp ks g p := by
    intro st h1 h2 h3 h4 h5 h6 hcks hspqr p hp
    unfold trStateProxyRoots at hp
    dsimp only [stateAnchorPair] at hp
    rw [h1, h2, h3, h4, h5, h6] at hp
    simp only [List.getLast?_singleton, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, or_assoc] at hp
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
    · exact hcks
    · exact hu32 _ _ h
    · exact hu32 _ _ h
    · exact nSid
    · exact hnat _ _ h
    · exact hspqr
    · exact nEmpty
    · exact nCk0
    · exact nTail
    · exact nPk10
    · exact nCk0
    · exact hu32 _ _ h
    · exact hnat _ _ h
  constructor
  · intro ls hls p hp
    rcases List.mem_cons.mp hls with rfl | hls'
    · exact hst_one (canonicalStA tr₁) rfl rfl rfl rfl rfl rfl nCks0 nSpqr0 p hp
    · rcases List.mem_cons.mp hls' with rfl | hnil
      · exact hst_one (encSt tr₂ (canonicalStA tr₁) 64) rfl rfl rfl rfl rfl rfl nCks1 nSpqr1 p hp
      · cases hnil
  · intro ls hls
    rcases List.mem_cons.mp hls with rfl | hls'
    · exact ⟨nCk0, nTail⟩
    · rcases List.mem_cons.mp hls' with rfl | hnil
      · exact ⟨nCk0, nTail⟩
      · cases hnil

theorem visClean38_sends_eq {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    ((visClean38 tr₁).filter (·.kind == .send)).flatMap (·.terms) =
      [(canonicalOut tr₁).ek, (canonicalOut tr₁).ct, encOut tr₂ (canonicalStA tr₁) 64 45] := by
  intro tr₁ tr₂
  have hv0 := stepView_step0Clean38 hA hB hnA hnB
  have hv1 := stepView_step1Clean38 hA hB hnA hnB
  unfold visClean38; rw [hv0, hv1, List.filter_append]
  have hf0 : ∀ (e0 : VisEntry), e0.kind = .recv →
      ((e0 :: (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
        [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
        (·.kind == .send)) = [] := by
    intro e0 he0; rw [List.filter_eq_nil_iff]; intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [he0]
    · rcases List.mem_append.mp hv' with hv1' | hv2'
      · rcases List.mem_cons.mp hv1' with rfl | hkc
        · decide
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
      · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
  rw [hf0 _ rfl, List.nil_append]; rfl

theorem visClean38_pts_eq {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    plaintextTermsKg (visClean38 tr₁) = [randTerm tr₂.length 32] := by
  intro tr₁ tr₂
  have hv0 := stepView_step0Clean38 hA hB hnA hnB
  have hv1 := stepView_step1Clean38 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  unfold plaintextTermsKg visClean38; rw [hv0, hv1, List.filter_append]
  have hf0 : ∀ (e0 : VisEntry), e0.kind = .recv →
      ((e0 :: (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
        [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
        (·.kind == .pt)) = [] := by
    intro e0 he0; rw [List.filter_eq_nil_iff]; intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [he0]
    · rcases List.mem_append.mp hv' with hv1' | hv2'
      · rcases List.mem_cons.mp hv1' with rfl | hkc
        · decide
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
      · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
  rw [hf0 _ rfl, List.nil_append, hlen2]; rfl

/-- Generic `MemoCollisionOnKeygen` refutation on the Clean-38 prefix (`ssClean38`, `visClean38`)
under `swap16Sem` / `swap16Ghost` for any custom `shapeFn`, `newCand`, and `newTerms`. -/
theorem not_memoCollisionOnKeygen_clean38_swap16
    {interp : ExternInterpretation} {ks : KeygenSetup}
    {shapeFn : Nat → Bytes} {newCand : List CandEntry} {newTerms : List Bytes}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64)
    (hshape_le : ∀ c ∈ allDagCands38, c.shapeTag ≠ 0 →
      shapeFn38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
        (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64 c.shapeTag = shapeFn c.shapeTag)
    (hnb_new : ∀ t ∈ newTerms, NoBareRand16 interp ks (cleanGhost38Kg ks) t)
    (hcov_new : ∀ t ∈ newTerms,
      ListCovers ([randTerm (step0Clean38.next (setupTraceN ks)).length 32] ++ [])
        shapeFn newCand
        (gamma' interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks)) t).memo)
    (hb_nc : noCandCollisionHsBool newCand allDagCands38 anchorSfxs38 = true)
    (hextra : extraLeavesDisjointBool (allDagCands38 ++ newCand)
      anchorSfxs38 (extraSetupLeavesKg ks) = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) (cleanGhost38Kg ks)
        (fun u => u.AttackerKnows (runTraceN ks ssClean38)) (runTraceN ks ssClean38)
        (visClean38 (setupTraceN ks)) newTerms [] := by
  let tr₁ := setupTraceN ks
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg ks
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
    simp [g, cleanGhost38Kg, KeygenSetup.fresh]
  have h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraSetupLeavesKg ks := by
    simp [extraSetupLeavesKg, hnB]
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hnb_roots, hnb_anc⟩ :=
    noBareRand16_trStateProxyRoots_clean38 (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hProxyAll38 := listCovers_proxyRoots38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have hProxyAll : ListCovers ([randTerm tr₂.length 32] ++ []) shapeFn allDagCands38
      ((proxyRoots38 tr₁ tr₂ 64).flatMap fun t => (gamma' interp Ssw gsw t).memo) := by
    intro entry hentry
    obtain ⟨c, hc_mem, h1, h2, h3, h4⟩ := hProxyAll38 entry hentry
    exact ⟨c, hc_mem, h1, h2, fun hnz => (h3 hnz).trans (hshape_le c hc_mem hnz), h4⟩
  have hProxySub : ListCovers ([randTerm tr₂.length 32] ++ []) shapeFn allDagCands38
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
  refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := [])
    h16 h16_in (storedStatesN_clean38 hA hB hnA hnB)
    (visClean38_sends_eq hA hB hnA hnB) (visClean38_pts_eq hA hB hnA hnB)
    hnb_new (listCovers_flatMap_of_forall hcov_new)
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hNBs.1
      · exact hNBs.2.1
      · rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    hnb_roots hnb_anc ?_ hProxySub
    (anchors_mem_anchorSfxs38 hc hreal hSpqrSwap hPinsSwap) hb_nc hextra
  intro i ls hget
  rcases pqxdhState_clean38_cases hA hB hnA hnB i ls hget with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨.rand 0 32 (by omega), fun entry hentry =>
      hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
  · exact Or.inl ⟨.rand 5 32 (by omega), fun entry hentry =>
      hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
  · exact Or.inl ⟨.rand 10 32 (by omega), fun entry hentry =>
      hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
  · exact Or.inr ⟨Or.inr rfl, 16, 64, by decide, rfl, h16 ▸ h16_in⟩
  · refine Or.inr ⟨Or.inl rfl, 22, 32, by decide, rfl, ?_⟩
    have h22 : g.σ 22 32 = keygenSpkSec ks.coinsA := by simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
    rw [h22]; simp [extraSetupLeavesKg, hnB]
  · refine Or.inr ⟨Or.inl rfl, 28, 64, by decide, rfl, ?_⟩
    have h28 : g.σ 28 64 = keygenLrKyberSeed ks.coinsA := by simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
    rw [h28]; simp [extraSetupLeavesKg, hnB]

/-- Shared `gamma` evaluations for Clean-38 `encOut` / `encParsedMsg` fields under `realOpaqueSem`. -/
theorem gamma_clean38_encMsg_fields
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let g := cleanGhost38Kg ks
    let S := realOpaqueSem interp
    gamma interp S g o.ek = pkEkVal38 ∧
    gamma interp S g o.ct = compKyberCt0 ∧
    gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes ∧
    gamma interp S g (encMac tr₂ stA 64 45) = encMacFast ∧
    gamma interp S g (encOut tr₂ stA 64 45) = encOutVal38 ∧
    pubBytes interp (keygenIkSec ks.coinsA) = pk0Val38 ∧
    gamma interp S g (encCiphertext tr₂ stA 64 45) = encCipFast ∧
    gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = pkDhsFast ∧
    gamma interp S g (encPqMsg tr₂ stA 64) =
      spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
  intro tr₁ tr₂ o stA g S
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by simp [g, cleanGhost38Kg, KeygenSetup.fresh]
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ := gamma_o_ek_ct_real hreal hPinsSwap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gamma_swap16_eq h16 hNBs.1, hγ_ek_sw, pkEkVal38_eq]
  · rw [gamma_swap16_eq h16 hNBs.2.1, hγ_ct_sw]
  · rw [gamma_swap16_eq h16 (h45 ▸ hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), h45]; exact hPinsSwap.hencWire
  · rw [gamma_swap16_eq h16 (h45 ▸ hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), h45]
    exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · rw [gamma_swap16_eq h16 (h45 ▸ hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), encOutVal38_eq, h45]
    exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · have hikA : keygenIkSec ks.coinsA = hbAliceId := hcompat.2.2.2.2.2.2.2.2.1.trans hw.haliceId
    rw [hikA, pubBytes_eq_x25519PubBytesFast hreal hbAliceId_len32]; exact pk0Val38_eq.symm
  · have hNB_seed := (noBareRand16_kdfCk hNBs.2.2.2.2.2.2.2.2.2.1).2
    have hNB_salt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 45) := by
      dsimp only [stA, canonicalStA]; rw [h45, encSalt_iniAliceStartState_eq_spqrChainKey]
      exact .spqrChainKey hNBs.2.2.2.2.1 (.lit _) (.lit _)
    have hNB_cip : NoBareRand16 interp ks g (encCiphertext tr₂ stA 64 45) :=
      .sym (noBareRand16_trMsgKeys hNB_salt hNB_seed).1
        (noBareRand16_trMsgKeys hNB_salt hNB_seed).2.2 hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [gamma_swap16_eq h16 hNB_cip]; rw [h45]
    have dAkCk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dAkIv := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hk32 : (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey).length = 32 := by
      rw [dAkCk.1]; exact hmacSha256Fast_length _ _
    have hiv16 : 16 ≤ (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv).length := by
      rw [dAkIv.1]; change 16 ≤ (hkdfBlock3Fast _ _).length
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
  · rw [gamma_swap16_eq h16 (.dhPk hNBs.2.2.2.2.2.2.2.2.1)]
    exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1.1
  · have hNB_pq : NoBareRand16 interp ks g (encPqMsg tr₂ stA 64) :=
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

/-- Boolean checker for honest Clean-38 Call-2 `bob recv` (shared by `N22`, `N39`). -/
@[expose] def checkHonestRecv38Kg (evRecvKg : RunEvent) : Bool :=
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

private theorem listCovers_encOut_clean38
    {interp : ExternInterpretation} {ks : KeygenSetup}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    ListCovers [randTerm tr₂.length 32]
      (shapeFn38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks)) tr₁ tr₂ 64)
      (allDagCands38 ++ [])
      (gamma' interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
        (encOut tr₂ (canonicalStA tr₁) 64 45)).memo := by
  intro tr₁ tr₂
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp ks) hPinsSwap
  rw [List.append_nil, h45]
  exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

private theorem checkHonestRecv38Kg_elim {ev2Kg : RunEvent}
    (hrecv : checkHonestRecv38Kg ev2Kg = true) :
    ∃ (tag : BitVec 8) (body : HwBytes) (p : DY.Libsignal.Composed.Refinement.PreKeyFields),
      ev2Kg.cmd = .recv ⟨aliceUuid, 1⟩ ∧
      ev2Kg.input = tag :: body ∧
      tag ≠ wireWhisperTag ∧
      parsePreKeyWire (tag :: body) = some p ∧
      p.version = 4 ∧
      p.signedPreKeyId = 1#32 ∧
      p.kyberPreKeyId = some 1#32 ∧
      p.preKeyId = none ∧
      p.identityKey.take 33 = ecKey pk0Val38 ∧
      p.baseKey.take 33 = ecKey pkEkVal38 ∧
      p.kyberCiphertext = some (kyberKey compKyberCt0) ∧
      p.inner.ciphertext = encCipFast ∧
      p.inner.senderRatchetKey.bytes.toList = pkDhsFast ∧
      p.inner.counter.toNat = 0 ∧
      p.inner.messageVersion.toNat = 4 ∧
      p.inner.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes ∧
      p.message = encOutVal38 ∧
      (preKeySpqrIndex p = 0 ∨ preKeySpqrIndex p = 1) := by
  unfold checkHonestRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire ev2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hpm⟩, hspqrIdx⟩ := hmatch
  obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
  rcases hinp : ev2Kg.input with _ | ⟨tag, body⟩
  · rw [hinp] at hp; cases hp
  have htag : tag ≠ wireWhisperTag := by rw [hinp] at hRecvHead; simpa using hRecvHead
  refine ⟨tag, body, p, hRecvCmd, rfl, htag, hinp ▸ hp, hver, hspkId, hkpkId, hopk, hik, hbk, hkc,
    hct_i.trans hq_ct, ?_, ?_, ?_, hpq_i.trans hq_pq, hpm, hspqrIdx⟩
  · rw [hrk_i, hq_rk]
  · rw [hcnt_i, hq_cnt]
  · rw [hver_i, hq_ver]

theorem parseTrSignalMsg_encOut_clean38 (ks : KeygenSetup) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let stA := canonicalStA tr₁
    parseTrSignalMsg (encOut tr₂ stA 64 45) = some
      { wire := encWire tr₂ stA 64 45, mac := encMac tr₂ stA 64 45, version := messageVersion,
        ratchetKey := DY.DiffieHellman.dhPk stA.dhs, counter := 0,
        ciphertext := encCiphertext tr₂ stA 64 45, pqRatchet := encPqMsg tr₂ stA 64 } := by
  intro tr₁ tr₂ stA
  have hmac_len : (encMac tr₂ stA 64 45).length = DY.Trunc.trunc8Length := by
    unfold encMac DY.Libsignal.TripleRatchet.computeMac DY.Libsignal.TripleRatchet.hmac
    rw [length_trunc8, length_kdfExtract, trunc8Length_eq_8]; rfl
  have hl : (DY.Concat.concat (encWire tr₂ stA 64 45) (encMac tr₂ stA 64 45)).length -
      DY.Trunc.trunc8Length = (encWire tr₂ stA 64 45).length := by
    rw [DY.Concat.length_concat, hmac_len, Nat.add_sub_cancel]
  unfold parseTrSignalMsg encOut
  rw [hl, DY.Concat.split_concat]
  simp only [bind, Option.bind, encWire, trHonestWireMsg, DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

/-- Generic `preKeyRepresentationsOnKeygen` membership for Clean-38 `encOut` with arbitrary
`ekTerm`/`ctTerm` (abstracting computed `HwBytes` to avoid kernel WHNF expansion). -/
theorem clean38_mem_preKeyReps_abstract
    {interp : ExternInterpretation} {ks : KeygenSetup}
    {rawInput : HwBytes} {p : DY.Libsignal.Composed.Refinement.PreKeyFields}
    {ekTerm ctTerm : Bytes} {ekB ctB wireB macB xMsgB pubAB cipB rkB pqB : HwBytes}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (hk_ek : ekTerm.AttackerKnows (runTraceN ks ssClean38))
    (hk_ct : ctTerm.AttackerKnows (runTraceN ks ssClean38))
    (hp' : parsePreKeyWire rawInput = some p)
    (hver : p.version = 4) (hspkId : p.signedPreKeyId = 1#32)
    (hkpkId : p.kyberPreKeyId = some 1#32) (hopk : p.preKeyId = none)
    (hik : p.identityKey.take 33 = ecKey pubAB)
    (hbk : p.baseKey.take 33 = ecKey ekB)
    (hkc : p.kyberCiphertext = some (kyberKey ctB))
    (hct_eq : p.inner.ciphertext = cipB)
    (hrk_eq : p.inner.senderRatchetKey.bytes.toList = rkB)
    (hcnt_eq : p.inner.counter.toNat = 0)
    (hver_eq : p.inner.messageVersion.toNat = 4)
    (hpq_eq : p.inner.pqRatchet = pqB)
    (hpm : p.message = xMsgB) (hpm_eq : p.message = wireB ++ macB) (hmacB : macB.length = 8)
    (hγ_ek : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks) ekTerm = ekB)
    (hγ_ct : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks) ctTerm = ctB)
    (hγ_wire : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (encWire (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64 45) = wireB)
    (hγ_mac : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (encMac (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64 45) = macB)
    (hγ_xMsg : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (encOut (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64 45) = xMsgB)
    (hpubA : pubBytes interp (keygenIkSec ks.coinsA) = pubAB)
    (hγ_cip : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (encCiphertext (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64 45) = cipB)
    (hγ_rk : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (DY.DiffieHellman.dhPk (canonicalStA (setupTraceN ks)).dhs) = rkB)
    (hγ_pq : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks)
      (encPqMsg (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64) = pqB) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let stA := canonicalStA tr₁
    (⟨ekTerm, ctTerm, encOut tr₂ stA 64 45⟩ : PreKeyRepKg) ∈
      DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) (cleanGhost38Kg ks) (runTraceN ks ssClean38) rawInput := by
  intro tr₁ tr₂ stA
  obtain ⟨_, _, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
  have hparse_xMsg := parseTrSignalMsg_encOut_clean38 ks
  refine ⟨hk_ek, hk_ct, hk_encOut, ?_, p, hp', _, hparse_xMsg, ?_, ?_,
    spqrHeadedKg_trunc8 _, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨p, hp', hbk.trans (congrArg ecKey hγ_ek.symm),
      hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
      hpm.trans hγ_xMsg.symm, hver, hspkId,
      ⟨1#32, hkpkId, by decide, by change 1 ≤ ks.nB + 1; omega⟩,
      hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp', hopk⟩⟩
  · rw [hpm_eq, List.length_append, hmacB, Nat.add_sub_cancel, List.take_left' rfl]
    exact hγ_wire
  · rw [hpm_eq, List.length_append, hmacB, Nat.add_sub_cancel, List.drop_left' rfl]
    exact hγ_mac
  · exact hγ_cip.trans hct_eq.symm
  · exact hγ_rk.trans hrk_eq.symm
  · exact hγ_pq.trans hpq_eq.symm
  · exact hcnt_eq.symm
  · exact hver_eq.symm

/-- Specialized `clean38_mem_preKeyReps` plugging in `gamma_clean38_encMsg_fields`. -/
theorem clean38_mem_preKeyReps
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {rawInput : HwBytes} {p : DY.Libsignal.Composed.Refinement.PreKeyFields}
    {ekTerm ctTerm : Bytes} {ekB ctB : HwBytes}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64)
    (hk_ek : ekTerm.AttackerKnows (runTraceN ks ssClean38))
    (hk_ct : ctTerm.AttackerKnows (runTraceN ks ssClean38))
    (hp' : parsePreKeyWire rawInput = some p)
    (hver : p.version = 4) (hspkId : p.signedPreKeyId = 1#32)
    (hkpkId : p.kyberPreKeyId = some 1#32) (hopk : p.preKeyId = none)
    (hik : p.identityKey.take 33 = ecKey pk0Val38)
    (hbk : p.baseKey.take 33 = ecKey ekB)
    (hkc : p.kyberCiphertext = some (kyberKey ctB))
    (hct_eq : p.inner.ciphertext = encCipFast)
    (hrk_eq : p.inner.senderRatchetKey.bytes.toList = pkDhsFast)
    (hcnt_eq : p.inner.counter.toNat = 0)
    (hver_eq : p.inner.messageVersion.toNat = 4)
    (hpq_eq : p.inner.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes)
    (hpm : p.message = encOutVal38)
    (hγ_ek : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks) ekTerm = ekB)
    (hγ_ct : gamma interp (realOpaqueSem interp) (cleanGhost38Kg ks) ctTerm = ctB) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let stA := canonicalStA tr₁
    (⟨ekTerm, ctTerm, encOut tr₂ stA 64 45⟩ : PreKeyRepKg) ∈
      DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) (cleanGhost38Kg ks) (runTraceN ks ssClean38) rawInput := by
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  obtain ⟨_, _, hγ_wire, hγ_mac, hγ_xMsg, hpubA, hγ_cip, hγ_rk, hγ_pq⟩ :=
    gamma_clean38_encMsg_fields hc hreal hcompat hw hPinsSwap
  exact clean38_mem_preKeyReps_abstract hA hB hnA hnB hk_ek hk_ct hp' hver hspkId hkpkId hopk
    hik hbk hkc hct_eq hrk_eq hcnt_eq hver_eq hpq_eq hpm (hpm.trans encOutVal38_eq) encMacFast_len8
    hγ_ek hγ_ct hγ_wire hγ_mac hγ_xMsg hpubA hγ_cip hγ_rk hγ_pq

/-- Reusable Call-2 `not_nextEventCollidesKeygen` for honest Clean-38 `bob recv` (`N22`, `N39`). -/
theorem not_nextEventCollidesKeygen_honestRecv38
    {Rel : CryptoVerification.SignalSession.Inputs → Option CryptoVerification.SignalSession.Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {ev0Kg ev1Kg ev2Kg : RunEvent}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB) (hw : SameSetupAsHB w)
    (hpre : CleanPrefix38EventsKg ks w ev0Kg ev1Kg)
    (hrecv : checkHonestRecv38Kg ev2Kg = true)
    (hcol : checkNoCollision38Kg [] ks = true)
    (hex : DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) gN ssN visN
      ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg])) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        gN ssN visN ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg]) ev2Kg := by
  obtain ⟨tag, body, p, hRecvCmd, hinp, htag, hp', hver, hspkId, hkpkId, hopk, hik, hbk, hkc,
    hct_eq, hrk_eq, hcnt_eq, hver_eq, hpq_eq, hpm, hspqrIdx⟩ := checkHonestRecv38Kg_elim hrecv
  have hnotAct : ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg ks ([.run ev0Kg] ++ [.run ev1Kg])) p := by
    have hbobBk : activeBobBaseKeyKg ks ([.run ev0Kg] ++ [.run ev1Kg]) = none := by
      unfold activeBobBaseKeyKg nextBobBaseKeyKg
      simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
      rw [hpre.2.2.2.1, hpre.2.1,
        hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rfl
    rw [hbobBk]; rintro ⟨h, _⟩; cases h
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hPub := hex.1
  have hBob := extractBobPub_of_partyPublicMatches hc hcompat hPub.2
  have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat hw hBob
  obtain ⟨hCleanExp, hCleanNoRC⟩ := cleanPrefix38Kg_explains hc hreal hwf hPub hcompat hw hpre
  let tr₁ := setupTraceN ks
  let tr₂ := step0Clean38.next tr₁
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := cleanGhost38Kg ks) hA hB hnA hnB
  have hNB_xMsg : NoBareRand16 interp ks (cleanGhost38Kg ks) (encOut tr₂ (canonicalStA tr₁) 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCov_xMsg := listCovers_encOut_clean38 hc hreal hA hB hnA hnB hPinsSwap
  have hNoBob := not_bobStartCollidesKeygen_clean38_of_encWire hc hreal hcompat hw hBob
    hopk hkpkId hspqrIdx (parseTrSignalMsg_encOut_clean38 ks) rfl rfl rfl rfl hNB_xMsg hCov_xMsg hcol
  obtain ⟨hk_ek, hk_ct, _⟩ := attackerKnows_clean38 hA hB hnA hnB
  obtain ⟨hγ_ek, hγ_ct, _⟩ := gamma_clean38_encMsg_fields hc hreal hcompat hw hPinsSwap
  have hRep := clean38_mem_preKeyReps hc hreal hcompat hw hPinsSwap hk_ek hk_ct hp' hver hspkId
    hkpkId hopk hik hbk hkc hct_eq hrk_eq hcnt_eq hver_eq hpq_eq hpm hγ_ek hγ_ct
  have hCleanExp' : DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) (cleanGhost38Kg ks)
      ssClean38 (visClean38 tr₁) ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg]) := by
    rw [List.cons_append, List.nil_append]; exact hCleanExp
  have hCleanNoRC' : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp) (cleanGhost38Kg ks)
      ssClean38 ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg]) := by
    rw [List.cons_append, List.nil_append]; exact hCleanNoRC
  exact not_nextEventCollidesKeygen_prekey_start hRecvCmd hinp htag hp' hnotAct
    hCleanExp' hCleanNoRC' hRep hNoBob

end BugInjection.Proofs.Binary.NodesClean38Common
