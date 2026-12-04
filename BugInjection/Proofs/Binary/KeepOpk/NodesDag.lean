/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDataReal
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Network

/-!
# M1/M2/M3 `SafeEntryKg` Engine & Certified DAG Walk for `KeepOpkCli` (`NodesDag.lean`)

Provides the `NoDhFlip`-free `MemoCollisionOnKeygen` refutation engine for `KeepOpkCli` (and
`N33PrekeyOmittedOtpkRemovalCli`):
1. Structural `ShiftBaseOk` / `DhSkIn` / `ShiftTermReady` combinators (including `dh (dhPk a) b`
   without ever evaluating `Ord DY.Bytes`).
2. `SafeEntryKg` and `not_memoCollisionOnKeygen_of_safeEntryKg` using `ShiftLiftGamma.gamma'_memo_shiftTerm`
   (3-way M1/M2/M3 decomposition, where every M3 flipped `dhPk (shiftTerm b)` hits its existing
   DAG node `id_pk < dagSize`), plus the kernel-checked `ko_extraLeaves_ok` certificate.
3. Certified real-primitive DAG walk (`SetupDag`, `Session1Dag`, `StB1Dag`, `Session2Dag`) exposing
   all 9 honest X25519 `dhPk` `TermAtR` certificates and all `SafeMemoR` / `TermAtR` nodes for
   `m = 2` and `m = 5`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag

open scoped LibsignalBinary.Proofs.Common.RflKernel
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
open DY (Bytes ExecTrace Participant Trace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH
  (PQXDHState serializedIk agree pqxdhIkm pqxdhKdf pqxdhLabel discontinuity)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain lit litByte createChain kdfRk kdfCk
   trMsgKeys computeMac trHonestWireMsg messageVersion spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   PreKeyFields PreKeyRep TrialCtx randTerm litOf gamma gamma' pubBytes secretBytes
   setupTrace setupPublic runSteps runTrace stepView
   node assumedInjective plaintextTerms prefixTerms principalTerms
   storedStates storedSecrets RunMatches Explains)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup MemoCollisionOnKeygen assumedInjectiveKg
   keygenLrKyberSeed plaintextTermsKg prefixTermsKeygen principalTermsKeygen
   realOpaqueSem setupTraceN storedSecretsKg storedStatesN)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_random ms_pack_lit ms_pack_concat ms_pack_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig encSt createChain_comm)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk cB'Opk t4Opk t5Opk t4Opk_length t5Opk_length t7Opk_length)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (serialize_local_pqxdh_eq_bridge slowString_serialize_eq slowNat_serialize_succ
   slowNat_serialize_zero uint32_serialize_singleton bool_serialize_singleton
   concatPrefixes_cons concatPrefixes_nil alice_utf8_sizes bob_utf8_sizes)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup
  (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (RealSpqrMatch gamma_spqrChainKey_real_ko)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 trace_eq_evs ev ev_not_rejected ev1_to_ev2 ev4_to_ev5
   ev0Coins_eq ev1In_eq ev1InF ev1Coins_eq ev2In_eq ev2Coins_eq
   ev3Coins_eq ev4In_eq ev4InF ev4Coins_eq ev5In_eq ev0KyberEnt_eq ev3KyberEnt_eq
   ev1_facts ev4_facts p2 p5 parse_ev2 parse_ev5
   aliceBobAddrBytes serializeAddresses_alice_bob_eq)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens setupTrace_eq_t4Opk setupPublic_eqs
   s0Clean s1Clean s2Clean s3Clean s4Clean ssClean
   pt0Clean coins0Clean key0Clean pqm0Clean stA1Clean m0Clean trClean2 key0Clean_eq
   stB1Clean trClean3 o2Clean keys2Clean dhsA2Clean stA2_0Clean trClean4
   pt1Clean coins1Clean key1Opk key1Clean pqm1Clean stA2_1Clean m1Clean trClean5 key1Clean_eq
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok storedSecretsOpk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean stepView_s1 stepView_s4)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit gClean
   gClean_sigma_lt26 gClean_sigma_26 gClean_sigma_27 gClean_sigma_28
   gClean_sigma_35 gClean_sigma_36 gClean_sigma_42
   gClean_sigma_52 gClean_sigma_53 gClean_sigma_54
   gClean_sigma_61 gClean_sigma_62 gClean_addr)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (DagOp dagShape dagShape_unfold randTerm_eq_dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
  (SafeMemoR TermAtR SafeMemo2R
   spqrSend_shapesR encMsg_pins_pqMsg_of_ct
   safeMemoR_lit_short safeMemoR_plaintext safeMemoR_toSafeMemo2R
   safeMemo2R_recvTail
   termAtR_lit termAtR_rand termAtR_concat
   termAtR_dhPk termAtR_dh termAtR_kdf termAtR_trunc8
   termAtR_symEncPt termAtR_trWire termAtR_kemEncap termAtR_of_opaque
   safeMemoR_kemPk safeMemoR_spqrInit safeMemoR_recvSt safeMemoR_spqrSend
   termAtR_computeMac termAtR_trMsgKeys safeMemoR_trialTerms)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal
  (dagBytesReal dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta gamma'_patchInterpForKeygen
   patchInterpForKeygen patchInterpForKeygen_pubBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (assumedInjectiveKg_concat assumedInjectiveKg_lit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe Transparent dhSkSubterms
   dhNormalized_concat dhNormalized_dh dhNormalized_dhPk dhNormalized_kdf dhNormalized_kemEncap
   dhNormalized_kemPk dhNormalized_kemSS dhNormalized_lit dhNormalized_litOf
   dhNormalized_randTerm dhNormalized_spqrChainKey dhNormalized_spqrInit
   dhNormalized_spqrRecvSt dhNormalized_spqrSendKey dhNormalized_spqrSendMsg
   dhNormalized_spqrSendSt dhNormalized_sym dhNormalized_trWire dhNormalized_trunc
   dhSkSubterms_concat dhSkSubterms_dhPk dhSkSubterms_dh_pack dhSkSubterms_kdf
   dhSkSubterms_kemEncap dhSkSubterms_kemPk dhSkSubterms_kemSS dhSkSubterms_lit
   dhSkSubterms_rand dhSkSubterms_spqrChainKey dhSkSubterms_spqrInit dhSkSubterms_spqrRecvSt
   dhSkSubterms_spqrSendKey dhSkSubterms_spqrSendMsg dhSkSubterms_spqrSendSt
   dhSkSubterms_sym dhSkSubterms_trWire dhSkSubterms_trunc
   mapRandIdx_dhPk noOpaqueInDh_concat noOpaqueInDh_dh noOpaqueInDh_dhPk
   noOpaqueInDh_kdf noOpaqueInDh_kemEncap noOpaqueInDh_kemPk noOpaqueInDh_kemSS
   noOpaqueInDh_lit noOpaqueInDh_randTerm noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit
   noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg
   noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire noOpaqueInDh_trunc
   noRand11_17_concat noRand11_17_dh noRand11_17_dhPk noRand11_17_kdf noRand11_17_kemEncap
   noRand11_17_kemPk noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt
   noRand11_17_sym noRand11_17_trWire noRand11_17_trunc
   shiftGhost shiftIdx shiftRecvChain shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg shiftSafe_spqrSendSt
   shiftSafe_trWire shiftTerm transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (MemoShiftMem gamma'_memo_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel shiftLocalTR shiftTraceRel_storedStates shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StrictShiftSafe assumedInjectiveKg_shiftTerm strictShiftSafe_concat
   strictShiftSafe_dh strictShiftSafe_dhPk strictShiftSafe_kdf strictShiftSafe_kemEncap
   strictShiftSafe_kemPk_16 strictShiftSafe_kemSS strictShiftSafe_lit
   strictShiftSafe_randTerm strictShiftSafe_sym strictShiftSafe_to_shiftSafe
   strictShiftSafe_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ShiftMemoTermOk shiftExtraLeavesKg storedSecretsKg_decomp trStateProxyRoots_shiftLocalTR)

attribute [local irreducible] ev

/-! ## 1. Structural `ShiftTermReady` Combinators (Zero `NoDhFlip`) -/

/-- The 4 `ShiftLiftGamma.gamma'_memo_shiftTerm` preconditions (`DhNormalized`, `NoOpaqueInDh`,
`StrictShiftSafe`, `NoRand11_17`) without `NoDhFlip`. -/
@[expose] def ShiftBaseOk (t : Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ StrictShiftSafe t ∧ NoRand11_17 t

/-- Every DH secret subterm `b ∈ dhSkSubterms t` satisfies `P b`. -/
@[expose] def DhSkIn (P : Bytes → Prop) (t : Bytes) : Prop :=
  ∀ b ∈ dhSkSubterms t, P b

/-- Combined readiness invariant for lifting `t` through `ShiftLiftGamma.gamma'_memo_shiftTerm`. -/
@[expose] def ShiftTermReady (P : Bytes → Prop) (t : Bytes) : Prop :=
  ShiftBaseOk t ∧ DhSkIn P t

theorem shiftTermReady_mono {P Q : Bytes → Prop} {t : Bytes}
    (hPQ : ∀ b, P b → Q b) (ht : ShiftTermReady P t) : ShiftTermReady Q t :=
  ⟨ht.1, fun b hb => hPQ b (ht.2 b hb)⟩

theorem shiftBaseOk_of_shiftMemoTermOk {L₀ Δ : Nat} {t : Bytes}
    (h : ShiftMemoTermOk L₀ Δ t) : ShiftBaseOk t :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem shiftTermReady_rand {P : Bytes → Prop} {ts sz : Nat}
    (hs : sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64))
    (hn11 : ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64)) :
    ShiftTermReady P (randTerm ts sz) :=
  ⟨⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz,
    strictShiftSafe_randTerm hs, (noRand11_17_randTerm ts sz).mpr hn11⟩,
   fun _ hb => by rw [show randTerm ts sz = ({ timestamp := ts, size := sz } : DY.Random.Random Bytes).pack from rfl,
     dhSkSubterms_rand] at hb; cases hb⟩

theorem shiftTermReady_rand_32 {P : Bytes → Prop} (ts : Nat) :
    ShiftTermReady P (randTerm ts 32) :=
  shiftTermReady_rand (Or.inr (by omega)) (by omega)

theorem shiftTermReady_lit {P : Bytes → Prop} (ba : ByteArray) :
    ShiftTermReady P (DY.Literal.literalToBytes ba) :=
  ⟨⟨dhNormalized_lit ba, noOpaqueInDh_lit ba, strictShiftSafe_lit ba, noRand11_17_lit ba⟩,
   fun _ hb => by rw [show DY.Literal.literalToBytes ba = ({ lit := ba } : DY.Literal.Literal.SubF Bytes).pack from rfl,
     dhSkSubterms_lit] at hb; cases hb⟩

theorem shiftTermReady_concat {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b) :
    ShiftTermReady P (DY.Concat.concat a b) :=
  ⟨⟨dhNormalized_concat.mpr ⟨ha.1.1, hb.1.1⟩,
    noOpaqueInDh_concat.mpr ⟨ha.1.2.1, hb.1.2.1⟩,
    strictShiftSafe_concat.mpr ⟨ha.1.2.2.1, hb.1.2.2.1⟩,
    noRand11_17_concat.mpr ⟨ha.1.2.2.2, hb.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_concat, List.mem_append] at hu
     rcases hu with h1 | h2
     · exact ha.2 u h1
     · exact hb.2 u h2⟩

theorem shiftTermReady_dhPk {P : Bytes → Prop} {s : Bytes} (hs : ShiftTermReady P s) :
    ShiftTermReady P (dhPk s) :=
  ⟨⟨dhNormalized_dhPk.mpr hs.1.1,
    noOpaqueInDh_dhPk.mpr hs.1.2.1,
    strictShiftSafe_dhPk.mpr hs.1.2.2.1,
    noRand11_17_dhPk.mpr hs.1.2.2.2⟩,
   fun u hu => by rw [dhSkSubterms_dhPk] at hu; exact hs.2 u hu⟩

theorem shiftTermReady_dh_dhPk {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b)
    (hta : Transparent a) (htb : Transparent b)
    (hPa : P a) (hPb : P b) :
    ShiftTermReady P (DY.DiffieHellman.dh (dhPk a) b) := by
  refine ⟨⟨dhNormalized_dh (dhNormalized_dhPk.mpr ha.1.1) hb.1.1,
    noOpaqueInDh_dh (noOpaqueInDh_dhPk.mpr ha.1.2.1) hb.1.2.1 (fun s hs => ?_),
    strictShiftSafe_dh (strictShiftSafe_dhPk.mpr ha.1.2.2.1) hb.1.2.2.1,
    noRand11_17_dh (noRand11_17_dhPk.mpr ha.1.2.2.2) hb.1.2.2.2⟩, ?_⟩
  · have hseq : s = a := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
    exact ⟨hseq ▸ hta, htb⟩
  · intro u hu
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
      DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack] at hu
    split at hu
    · rw [dhSkSubterms_dh_pack] at hu
      dsimp only at hu
      rw [DY.BytesView.view_pack] at hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | h1 | h2
      · exact hPb
      · change u ∈ dhSkSubterms (dhPk a) at h1
        rw [dhSkSubterms_dhPk] at h1; exact ha.2 u h1
      · exact hb.2 u h2
    · rw [dhSkSubterms_dh_pack] at hu
      dsimp only at hu
      rw [DY.BytesView.view_pack] at hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | h1 | h2
      · exact hPa
      · change u ∈ dhSkSubterms (dhPk b) at h1
        rw [dhSkSubterms_dhPk] at h1; exact hb.2 u h1
      · exact ha.2 u h2

theorem shiftTermReady_kdf {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b) :
    ShiftTermReady P (DY.KdfExtract.kdfExtract a b) :=
  ⟨⟨dhNormalized_kdf.mpr ⟨ha.1.1, hb.1.1⟩,
    noOpaqueInDh_kdf.mpr ⟨ha.1.2.1, hb.1.2.1⟩,
    strictShiftSafe_kdf.mpr ⟨ha.1.2.2.1, hb.1.2.2.1⟩,
    noRand11_17_kdf.mpr ⟨ha.1.2.2.2, hb.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_kdf, List.mem_append] at hu
     rcases hu with h1 | h2
     · exact ha.2 u h1
     · exact hb.2 u h2⟩

theorem shiftTermReady_sym {P : Bytes → Prop} {k iv m : Bytes}
    (hk : ShiftTermReady P k) (hiv : ShiftTermReady P iv) (hm : ShiftTermReady P m) :
    ShiftTermReady P (DY.SymEnc.symEnc k iv m) :=
  ⟨⟨dhNormalized_sym.mpr ⟨hk.1.1, hiv.1.1, hm.1.1⟩,
    noOpaqueInDh_sym.mpr ⟨hk.1.2.1, hiv.1.2.1, hm.1.2.1⟩,
    strictShiftSafe_sym.mpr ⟨hk.1.2.2.1, hiv.1.2.2.1, hm.1.2.2.1⟩,
    noRand11_17_sym.mpr ⟨hk.1.2.2.2, hiv.1.2.2.2, hm.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_sym, List.mem_append, List.mem_append] at hu
     rcases hu with (h1 | h2) | h3
     · exact hk.2 u h1
     · exact hiv.2 u h2
     · exact hm.2 u h3⟩

theorem shiftTermReady_trunc {P : Bytes → Prop} {a : Bytes} (ha : ShiftTermReady P a) :
    ShiftTermReady P (DY.Trunc.trunc8 a) :=
  ⟨⟨dhNormalized_trunc.mpr ha.1.1,
    noOpaqueInDh_trunc.mpr ha.1.2.1,
    strictShiftSafe_trunc.mpr ha.1.2.2.1,
    noRand11_17_trunc.mpr ha.1.2.2.2⟩,
   fun u hu => by rw [dhSkSubterms_trunc] at hu; exact ha.2 u hu⟩

theorem shiftTermReady_kemPk_16 {P : Bytes → Prop} :
    ShiftTermReady P (kemPk (randTerm 16 64)) :=
  ⟨⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64),
    noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm 16 64),
    strictShiftSafe_kemPk_16,
    noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by omega))⟩,
   fun _ hu => by
     rw [dhSkSubterms_kemPk,
       show randTerm 16 64 = ({ timestamp := 16, size := 64 } : DY.Random.Random Bytes).pack from rfl,
       dhSkSubterms_rand] at hu
     cases hu⟩

theorem shiftTermReady_kemEncap {P : Bytes → Prop} {pk e : Bytes}
    (hpk : ShiftTermReady P pk) (he : ShiftTermReady P e) :
    ShiftTermReady P (kemEncap pk e).1 ∧ ShiftTermReady P (kemEncap pk e).2 :=
  ⟨⟨⟨(dhNormalized_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.1, he.1.1⟩,
     (noOpaqueInDh_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.2.1, he.1.2.1⟩,
     strictShiftSafe_kemEncap hpk.1.2.2.1 he.1.2.2.1,
     (noRand11_17_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.2.2.2, he.1.2.2.2⟩⟩,
    fun u hu => by
      have h := dhSkSubterms_kemEncap { pk, entropy := e }
      change dhSkSubterms (kemEncap pk e).1 = _ at h
      rw [h, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpk.2 u h1
      · exact he.2 u h2⟩,
   ⟨⟨(dhNormalized_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.1, he.1.1⟩,
     (noOpaqueInDh_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.2.1, he.1.2.1⟩,
     strictShiftSafe_kemSS hpk.1.2.2.1 he.1.2.2.1,
     (noRand11_17_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.2.2.2, he.1.2.2.2⟩⟩,
    fun u hu => by
      have h := dhSkSubterms_kemSS { pk, entropy := e }
      change dhSkSubterms (kemEncap pk e).2 = _ at h
      rw [h, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpk.2 u h1
      · exact he.2 u h2⟩⟩

theorem shiftTermReady_trWire {P : Bytes → Prop} {v : UInt8} {rk : Bytes} {c pc : UInt32}
    {ct pq : Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : ShiftTermReady P rk) (hct : ShiftTermReady P ct) (hpq : ShiftTermReady P pq) :
    ShiftTermReady P (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  let x : DY.TrWire.TrWireMsg.SubF Bytes :=
    { version := v, senderRatchetKey := rk, counter := c,
      previousCounter := pc, ciphertext := ct, pqRatchet := pq, encodingVariation := ev }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_trWire.mpr ⟨hrk.1.1, hct.1.1, hpq.1.1⟩,
    noOpaqueInDh_trWire.mpr ⟨hrk.1.2.1, hct.1.2.1, hpq.1.2.1⟩,
    fun i ks g => (shiftSafe_trWire i ks g).mpr
      ⟨hrk.1.2.2.1 i ks g, hct.1.2.2.1 i ks g, hpq.1.2.2.1 i ks g⟩,
    noRand11_17_trWire.mpr ⟨hrk.1.2.2.2, hct.1.2.2.2, hpq.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_trWire x, List.mem_append, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · exact hrk.2 u h1
  · exact hct.2 u h2
  · exact hpq.2 u h3

theorem shiftTermReady_spqrInit {P : Bytes → Prop} {ak params : Bytes}
    (hak : ShiftTermReady P ak) (hp : ShiftTermReady P params) :
    ShiftTermReady P (spqrInit ak params) := by
  let x : DY.Spqr.InitState.SubF Bytes := { authKey := ak, params }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_spqrInit.mpr ⟨hak.1.1, hp.1.1⟩,
    noOpaqueInDh_spqrInit.mpr ⟨hak.1.2.1, hp.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrInit i ks g).mpr ⟨hak.1.2.2.1 i ks g, hp.1.2.2.1 i ks g⟩,
    noRand11_17_spqrInit.mpr ⟨hak.1.2.2.2, hp.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_spqrInit x, List.mem_append] at hu
  rcases hu with h1 | h2
  · exact hak.2 u h1
  · exact hp.2 u h2

theorem shiftTermReady_spqrChainKey {P : Bytes → Prop} {ak params idx : Bytes}
    (hak : ShiftTermReady P ak) (hp : ShiftTermReady P params) (hi : ShiftTermReady P idx) :
    ShiftTermReady P (DY.Spqr.spqrChainKey ak params idx) := by
  let x : DY.Spqr.ChainKey.SubF Bytes := { authKey := ak, params, idx }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_spqrChainKey.mpr ⟨hak.1.1, hp.1.1, hi.1.1⟩,
    noOpaqueInDh_spqrChainKey.mpr ⟨hak.1.2.1, hp.1.2.1, hi.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrChainKey i ks g).mpr
      ⟨hak.1.2.2.1 i ks g, hp.1.2.2.1 i ks g, hi.1.2.2.1 i ks g⟩,
    noRand11_17_spqrChainKey.mpr ⟨hak.1.2.2.2, hp.1.2.2.2, hi.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_spqrChainKey x, List.mem_append, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · exact hak.2 u h1
  · exact hp.2 u h2
  · exact hi.2 u h3

theorem shiftTermReady_spqrSend {P : Bytes → Prop} {st coins : Bytes}
    (hst : ShiftTermReady P st) (hc : ShiftTermReady P coins) :
    ShiftTermReady P (spqrSend st coins).1 ∧
    ShiftTermReady P (spqrSend st coins).2.1 ∧
    ShiftTermReady P (spqrSend st coins).2.2 := by
  unfold DY.Spqr.spqrSend; dsimp only
  have h1 : ShiftTermReady P ({ st, coins } : DY.Spqr.SendState.SubF Bytes).pack :=
    ⟨⟨dhNormalized_spqrSendSt.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendSt.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendSt i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendSt.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendSt, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩
  have h3 : ShiftTermReady P ({ st, coins } : DY.Spqr.SendMsg.SubF Bytes).pack :=
    ⟨⟨dhNormalized_spqrSendMsg.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendMsg.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendMsg i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendMsg.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendMsg, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩
  split
  · next authKey params hview =>
    refine ⟨h1, ?_, h3⟩
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hview] at hp
    rw [← hp] at hst
    have hak : ShiftTermReady P authKey :=
      ⟨⟨(dhNormalized_spqrInit.mp hst.1.1).1,
        (noOpaqueInDh_spqrInit.mp hst.1.2.1).1,
        fun i ks g => ((shiftSafe_spqrInit i ks g).mp (hst.1.2.2.1 i ks g)).1,
        (noRand11_17_spqrInit.mp hst.1.2.2.2).1⟩,
       fun u hu => hst.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_left _ hu)⟩
    have hpar : ShiftTermReady P params :=
      ⟨⟨(dhNormalized_spqrInit.mp hst.1.1).2,
        (noOpaqueInDh_spqrInit.mp hst.1.2.1).2,
        fun i ks g => ((shiftSafe_spqrInit i ks g).mp (hst.1.2.2.1 i ks g)).2,
        (noRand11_17_spqrInit.mp hst.1.2.2.2).2⟩,
       fun u hu => hst.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_right _ hu)⟩
    refine shiftTermReady_spqrChainKey hak hpar ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact shiftTermReady_lit _
    | some d => cases d <;> exact shiftTermReady_lit _
  · refine ⟨h1, ?_, h3⟩
    exact ⟨⟨dhNormalized_spqrSendKey.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendKey.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendKey i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendKey.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendKey, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩

theorem shiftTermReady_spqrRecvSt {P : Bytes → Prop} {st msg : Bytes}
    (hst : ShiftTermReady P st) (hmsg : ShiftTermReady P msg) :
    ShiftTermReady P ({ st, msg } : DY.Spqr.RecvState.SubF Bytes).pack :=
  ⟨⟨dhNormalized_spqrRecvSt.mpr ⟨hst.1.1, hmsg.1.1⟩,
    noOpaqueInDh_spqrRecvSt.mpr ⟨hst.1.2.1, hmsg.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrRecvSt i ks g).mpr ⟨hst.1.2.2.1 i ks g, hmsg.1.2.2.1 i ks g⟩,
    noRand11_17_spqrRecvSt.mpr ⟨hst.1.2.2.2, hmsg.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_spqrRecvSt, List.mem_append] at hu
     rcases hu with h | h
     · exact hst.2 u h
     · exact hmsg.2 u h⟩

theorem shiftTermReady_concatPrefixes {P : Bytes → Prop} :
    ∀ (ps : List Bytes) {tail : Bytes},
      (∀ p ∈ ps, ShiftTermReady P p) →
      ShiftTermReady P tail →
      ShiftTermReady P (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, htail => by rw [concatPrefixes_nil]; exact htail
  | p :: ps, tail, hps, htail => by
    rw [concatPrefixes_cons]
    exact shiftTermReady_concat (hps p List.mem_cons_self)
      (shiftTermReady_concatPrefixes ps (fun q hq => hps q (List.mem_cons_of_mem _ hq)) htail)

theorem shiftTermReady_bool_ser {P : Bytes → Prop} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      ShiftTermReady P u := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact shiftTermReady_lit ba

theorem shiftTermReady_uint32_ser {P : Bytes → Prop} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      ShiftTermReady P u := by
  obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton x
  rw [hser]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact shiftTermReady_lit ba

theorem shiftTermReady_slowNat_ser {P : Bytes → Prop} :
    ∀ (n : Nat),
      ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n,
        ShiftTermReady P u
  | 0, u, hu => by rw [slowNat_serialize_zero] at hu; exact shiftTermReady_bool_ser false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    rcases hu with h | h
    · exact shiftTermReady_bool_ser true u h
    · exact shiftTermReady_slowNat_ser n u h

theorem shiftTermReady_slowString_ser {P : Bytes → Prop} (s : String) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s,
      ShiftTermReady P u := by
  rw [slowString_serialize_eq]; intro u hu; rw [List.mem_append] at hu
  rcases hu with h | h
  · exact shiftTermReady_slowNat_ser s.utf8ByteSize u h
  · rw [List.mem_singleton] at h; subst h; exact shiftTermReady_lit s.toUTF8

theorem shiftTermReady_recvTailTerm {P : Bytes → Prop} (c : RecvChain) :
    ShiftTermReady P (recvTailTerm c) := by
  unfold recvTailTerm
  refine shiftTermReady_concatPrefixes _ (fun u hu => ?_) (shiftTermReady_lit ByteArray.empty)
  rcases List.mem_append.mp hu with h | h
  · exact shiftTermReady_uint32_ser c.index u h
  · exact shiftTermReady_slowNat_ser c.rIdx u h

theorem dhSkSubterms_concatPrefixes_nil :
    ∀ (ps : List Bytes) {tail : Bytes},
      (∀ p ∈ ps, dhSkSubterms p = []) →
      dhSkSubterms tail = [] →
      dhSkSubterms (_root_.Comparse.concatPrefixes ps tail) = []
  | [], _, _, htail => by rw [concatPrefixes_nil]; exact htail
  | p :: ps, tail, hps, htail => by
    rw [concatPrefixes_cons, dhSkSubterms_concat, hps p List.mem_cons_self,
      dhSkSubterms_concatPrefixes_nil ps (fun q hq => hps q (List.mem_cons_of_mem _ hq)) htail]
    rfl

theorem dhSkSubterms_storedSecretsOpk :
    ∀ t ∈ storedSecretsOpk, dhSkSubterms t = [] := by
  have hser_rand : ∀ (ls : DY.PersistentLocalState.LocalState PQXDHState) (ts sz : Nat),
      ls.state.sk = randTerm ts sz → dhSkSubterms (DY.Comparse.serialize ls) = [] := by
    intro ls ts sz hsk
    rw [serialize_local_pqxdh_eq_bridge]
    refine dhSkSubterms_concatPrefixes_nil _ (fun p hp => ?_) ?_
    · simp only [List.mem_append] at hp
      rcases hp with hs | hb1 | hb2
      · have hr := shiftTermReady_slowString_ser (P := fun _ => False) ls.participant p hs
        cases h : dhSkSubterms p with
        | nil => rfl
        | cons x _ => exact False.elim (hr.2 x (by rw [h]; exact List.mem_cons_self))
      · have hr := shiftTermReady_bool_ser (P := fun _ => False) ls.state.kind.toBits.1 p hb1
        cases h : dhSkSubterms p with
        | nil => rfl
        | cons x _ => exact False.elim (hr.2 x (by rw [h]; exact List.mem_cons_self))
      · have hr := shiftTermReady_bool_ser (P := fun _ => False) ls.state.kind.toBits.2 p hb2
        cases h : dhSkSubterms p with
        | nil => rfl
        | cons x _ => exact False.elim (hr.2 x (by rw [h]; exact List.mem_cons_self))
    · rw [hsk]
      exact dhSkSubterms_rand ⟨ts, sz⟩
  intro t ht
  simp only [storedSecretsOpk, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact hser_rand _ 0 32 rfl
  · exact hser_rand _ 5 32 rfl
  · exact hser_rand _ 10 32 rfl
  · exact hser_rand _ 16 64 rfl
  · exact hser_rand _ 22 32 rfl

/-! ## 2. Kernel-Checked Extra-Leaf Disjointness & M1/M2/M3 `SafeEntryKg` Refutation -/

/-- Decidable suffix test matching `List.IsSuffix`. -/
@[expose] def isSuffixBool (s t : HwBytes) : Bool :=
  decide (s.length ≤ t.length) && (t.drop (t.length - s.length) == s)

private theorem not_isSuffix_of_bool_false {s t : HwBytes} (h : isSuffixBool s t = false) :
    ¬ (s <:+ t) := by
  intro hsuf
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsuf
  unfold isSuffixBool at h
  rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
  exact h hdrop

/-- Kernel-reducible 5-part disjointness check for `shiftExtraLeavesKg ks true` against the 200
real-primitive DAG nodes `dagBytesReal`. -/
@[expose] def extraLeavesDagDisjointBool (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  extraLeaves.all (fun e => decide (8 ≤ e.2.2.length)) &&
  extraLeaves.all (fun e => !(isSuffixBool [0x01#8, 0x00#8] e.2.2)) &&
  extraLeaves.all (fun e => (List.range dagSize).all (fun id => e.2.2 != dagBytesReal id)) &&
  extraLeaves.all (fun e₁ => extraLeaves.all (fun e₂ =>
    (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
    !(isSuffixBool e₂.2.2 e₁.2.2))) &&
  (List.range dagSize).all (fun id =>
    !(dagOp id).isAI || extraLeaves.all (fun e => !(isSuffixBool e.2.2 (dagBytesReal id))))

private theorem ko_extraLeaves_cert_forced :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDagDisjointBool
        (shiftExtraLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩ true)) = true := by
  rfl_kernel

theorem ko_extraLeaves_ok :
    extraLeavesDagDisjointBool (shiftExtraLeavesKg keygenSetup true) = true := by
  have h := ko_extraLeaves_cert_forced
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

/-- 4-way shifted memo-entry safety invariant for `KeepOpkCli` (`L₀ = 26, Δ = 18`). -/
@[expose] def SafeEntryKg (extraLeaves : List (Nat × Nat × HwBytes)) (ptsN : List Bytes)
    (z : Bytes × Bytes × HwBytes) : Prop :=
  (z.1 ∈ ptsN ∧ z.2.2.length < 8) ∨
  (assumedInjectiveKg z.1 = false ∧
    (z.2.2.length < 8 ∨
     [0x01#8, 0x00#8] <:+ z.2.2 ∨
     ∃ e ∈ extraLeaves, e.2.2 <:+ z.2.2 ∧ e.2.2.length < z.2.2.length)) ∨
  (∃ id < dagSize,
    z.2.1 = shiftTerm 26 18 (dagShape dagOp dagSize id) ∧
    z.2.2 = dagBytesReal id ∧
    (assumedInjectiveKg z.1 = true → (dagOp id).isAI = true)) ∨
  (∃ e ∈ extraLeaves, z = (randTerm e.1 e.2.1, randTerm e.1 e.2.1, e.2.2))

/-- 16-case `MemoCollisionOnKeygen` refutation from `SafeEntryKg` + `ko_extraLeaves_ok`. -/
theorem not_memoCollisionOnKeygen_of_safeEntryKg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms : List Bytes}
    (hExOk : extraLeavesDagDisjointBool (shiftExtraLeavesKg keygenSetup true) = true)
    (hPref : ∀ t ∈ prefixTermsKeygen keygenSetup tr vis,
      ∀ z ∈ (gamma' interp S g t).memo,
        SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (plaintextTermsKg vis) z)
    (hNew : ∀ t ∈ newTerms,
      ∀ z ∈ (gamma' interp S g t).memo,
        SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (plaintextTermsKg vis) z) :
    ¬ MemoCollisionOnKeygen interp keygenSetup S g known tr vis newTerms [] := by
  let extraLeaves := shiftExtraLeavesKg keygenSetup true
  unfold extraLeavesDagDisjointBool at hExOk
  simp only [Bool.and_eq_true] at hExOk
  obtain ⟨⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩, hE5⟩ := hExOk
  have hExLen : ∀ e ∈ extraLeaves, 8 ≤ e.2.2.length := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp hE1 e he)
  have hExNo0100 : ∀ e ∈ extraLeaves, ¬ ([0x01#8, 0x00#8] <:+ e.2.2) := fun e he =>
    not_isSuffix_of_bool_false (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hE2 e he)
  have hExNeDag : ∀ e ∈ extraLeaves, ∀ id < dagSize, e.2.2 ≠ dagBytesReal id := fun e he id hid =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hE3 e he) id (List.mem_range.mpr hid))
  have hExPair : ∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves,
      e₂.2.2 <:+ e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2 := by
    intro e₁ he₁ e₂ he₂ hsuf
    have h := List.all_eq_true.mp (List.all_eq_true.mp hE4 e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | hnot
    · exact ⟨h1, h2, h3⟩
    · exact False.elim (not_isSuffix_of_bool_false hnot hsuf)
  have hDagNoExSuf : ∀ id < dagSize, (dagOp id).isAI = true →
      ∀ e ∈ extraLeaves, ¬ (e.2.2 <:+ dagBytesReal id) := by
    intro id hid hai e he
    have h := List.all_eq_true.mp hE5 id (List.mem_range.mpr hid)
    simp only [hai, Bool.not_true, Bool.false_or] at h
    exact not_isSuffix_of_bool_false (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp h e he)
  have hAiLen : ∀ id < dagSize, (dagOp id).isAI = true → 8 ≤ (dagBytesReal id).length := by
    intro id hid hai
    have hn := dag_real_nodes_ok id hid
    unfold Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal.dagNodeRealFullOk at hn
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.2.1
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [List.append_nil] at hpt₁ hpt₂
  have hs₁ : SafeEntryKg extraLeaves (plaintextTermsKg vis) x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntryKg extraLeaves (plaintextTermsKg vis) x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩ | ⟨e₁, he₁, rfl⟩
  · -- x₁ is Pt
    rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have h8 := hAiLen id₂ hid₂ (hai₂ (hpt₁ hm₁).2.1)
      rw [hbytes, hb₂] at hlen₁; omega
    · have h8 := hExLen e₂ he₂
      dsimp only at hbytes; rw [hbytes] at hlen₁; omega
  · -- x₁ is NonInj
    rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h <;> simp_all
    · have hai₂' : (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁ | ⟨e, he, hsuf, _⟩
      · have h8 := hAiLen id₂ hid₂ hai₂'; rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁; exact dag_real_no_ai_0100 hid₂ hai₂' hsfx₁
      · rw [hbytes, hb₂] at hsuf; exact hDagNoExSuf id₂ hid₂ hai₂' e he hsuf
    · dsimp only at hbytes
      rcases hni₁ with hlt₁ | hsfx₁ | ⟨e, he, hsuf, hlt⟩
      · have h8 := hExLen e₂ he₂; rw [hbytes] at hlt₁; omega
      · rw [hbytes] at hsfx₁; exact hExNo0100 e₂ he₂ hsfx₁
      · rw [hbytes] at hsuf hlt
        obtain ⟨_, _, heq⟩ := hExPair e₂ he₂ e he hsuf
        rw [heq] at hlt; omega
  · -- x₁ is Dag
    rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · have h8 := hAiLen id₁ hid₁ (hai₁ (hpt₂ hm₂).2.1)
      rw [← hbytes, hb₁] at hlen₂; omega
    · have hai₁' : (dagOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases hni₂ with hlt₂ | hsfx₂ | ⟨e, he, hsuf, _⟩
      · have h8 := hAiLen id₁ hid₁ hai₁'; rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂; exact dag_real_no_ai_0100 hid₁ hai₁' hsfx₂
      · rw [← hbytes, hb₁] at hsuf; exact hDagNoExSuf id₁ hid₁ hai₁' e he hsuf
    · have hor : (dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := dag_real_no_collision id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq
      exact hsh (hsh₁.trans hsh₂.symm)
    · dsimp only at hbytes
      exact hExNeDag e₂ he₂ id₁ hid₁ (hbytes.symm.trans hb₁)
  · -- x₁ is Extra
    rcases hs₂ with ⟨_, hlen₂⟩ | ⟨_, hni₂⟩ | ⟨id₂, hid₂, _, hb₂, _⟩ | ⟨e₂, he₂, rfl⟩
    · have h8 := hExLen e₁ he₁; dsimp only at hbytes; rw [← hbytes] at hlen₂; omega
    · dsimp only at hbytes
      rcases hni₂ with hlt₂ | hsfx₂ | ⟨e, he, hsuf, hlt⟩
      · have h8 := hExLen e₁ he₁; rw [← hbytes] at hlt₂; omega
      · rw [← hbytes] at hsfx₂; exact hExNo0100 e₁ he₁ hsfx₂
      · rw [← hbytes] at hsuf hlt
        obtain ⟨_, _, heq⟩ := hExPair e₁ he₁ e he hsuf
        rw [heq] at hlt; omega
    · dsimp only at hbytes
      exact hExNeDag e₁ he₁ id₂ hid₂ (hbytes.trans hb₂)
    · dsimp only at hbytes hsh
      obtain ⟨h1, h2, _⟩ := hExPair e₁ he₁ e₂ he₂ (by rw [hbytes])
      rw [h1, h2] at hsh; exact hsh rfl

/-- Bridge: any legacy term `t0` satisfying `SafeMemo2R` and `ShiftTermReady P` (where every `P b`
maps to a `dhPk` DAG node) lifts to `SafeEntryKg` on `shiftTerm 26 18 t0` via
`ShiftLiftGamma.gamma'_memo_shiftTerm` (handling all three cases M1/M2/M3 without `NoDhFlip`). -/
theorem safeEntryKg_of_shiftTermReady
    {interp : ExternInterpretation} {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop}
    {t0 : Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        (gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 b) = dagBytesReal id ∧
      (dagOp id).isAI = true)
    (hsm2 : SafeMemo2R (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 t0)
    (hrdy : ShiftTermReady P t0) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 g0)
        (shiftTerm 26 18 t0)).memo,
      SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z := by
  let interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
  let S0 := bridgeSem interp keygenSetup
  have hmemo_patch : (gamma' interp S0 g0 t0).memo = (gamma' interp' S0 g0 t0).memo :=
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.memo
      (gamma'_patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB) S0 g0 t0).symm
  have hgam_patch : ∀ b, gamma interp S0 g0 b = gamma interp' S0 g0 b := fun b =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB) S0 g0 b).symm
  intro z hz
  rcases gamma'_memo_shiftTerm hc.1 (by decide : 18 ≤ 26) h11 h16 h17
      hrdy.1.1 hrdy.1.2.1 (strictShiftSafe_to_shiftSafe hrdy.1.2.2.1 interp keygenSetup g0)
      hrdy.1.2.2.2 z hz with
    ⟨y, hy, rfl, _, _⟩ | rfl | ⟨b, hb_mem, rfl, _, _, _⟩
  · -- (M1): image of legacy memo entry `y`
    rw [hmemo_patch] at hy
    rcases hsm2 y hy with ⟨hpt, hlen⟩ | ⟨hnai, hlt | hsfx⟩ | ⟨id, hid, hsh, hbs, hai⟩
    · exact Or.inl ⟨List.mem_map_of_mem hpt, hlen⟩
    · exact Or.inr (Or.inl ⟨by rw [assumedInjectiveKg_shiftTerm]; exact hnai, Or.inl hlt⟩)
    · exact Or.inr (Or.inl ⟨by rw [assumedInjectiveKg_shiftTerm]; exact hnai, Or.inr (Or.inl hsfx)⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨id, hid, congrArg (shiftTerm 26 18) hsh, hbs, fun haiKg => ?_⟩))
      rw [assumedInjectiveKg_shiftTerm] at haiKg
      exact hai haiKg
  · -- (M2): Bob last-resort Kyber seed `(16, 64, keygenLrKyberSeed coinsB)`
    refine Or.inr (Or.inr (Or.inr ⟨(16, 64, keygenLrKyberSeed keygenSetup.coinsB), ?_, rfl⟩))
    simp [shiftExtraLeavesKg]
  · -- (M3): flipped `dhPk (shiftTerm 26 18 b)` hits its existing DAG node `id < dagSize`!
    obtain ⟨id, hid, hsh_id, hbs_id, hai_id⟩ := hP_dag b (hrdy.2 b hb_mem)
    refine Or.inr (Or.inr (Or.inl ⟨id, hid, ?_, ?_, fun _ => hai_id⟩))
    · dsimp only
      rw [hsh_id]
      exact (mapRandIdx_dhPk (shiftIdx 26 18) b).symm
    · dsimp only
      rw [hgam_patch b, ← patchInterpForKeygen_pubBytes]
      exact hbs_id

/-! ## 3. `PQXDHState` Extra-Leaf Serialization Decomposition -/

private theorem concatPrefixes_memo_all_kg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List Bytes) (tail : Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (assumedInjectiveKg x.1 = false ∧
          gamma interp S g tail <:+ x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (assumedInjectiveKg x.1 = false ∧ x.2.2.length < 8)
  | [], _, _, x, hx => by rw [concatPrefixes_nil] at hx; exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [concatPrefixes_cons] at hx
    have hcat := ms_pack_concat interp S g ⟨p, _root_.Comparse.concatPrefixes ps tail⟩
    change gamma' interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps tail)) = _ at hcat
    rw [hcat] at hx
    simp only [DY.Libsignal.Composed.Refinement.gConcat0,
      DY.Libsignal.Composed.Refinement.concretizeConcat, node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos, hv_lt8⟩ := hps p List.mem_cons_self
    have hps_tail := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hconcat_suf : ∀ qs : List Bytes,
        gamma interp S g tail <:+ gamma interp S g (_root_.Comparse.concatPrefixes qs tail) := by
      intro qs
      induction qs with
      | nil => rw [concatPrefixes_nil]
      | cons q qs' ihq =>
        rw [concatPrefixes_cons]
        have hc := ms_pack_concat interp S g ⟨q, _root_.Comparse.concatPrefixes qs' tail⟩
        change gamma' interp S g (DY.Concat.concat q _) = _ at hc
        have hgb : gamma interp S g (DY.Concat.concat q (_root_.Comparse.concatPrefixes qs' tail)) =
            gamma interp S g q ++ gamma interp S g (_root_.Comparse.concatPrefixes qs' tail) := by
          unfold gamma; rw [hc]; rfl
        rw [hgb]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨assumedInjectiveKg_concat _ _,
        (hconcat_suf ps).trans (List.suffix_append _ _), ?_⟩)
      have hp_len : 0 < (gamma' interp S g p).bytes.length := by
        rw [hp_eq]
        have hl := ms_pack_lit interp S g { lit := v }
        change gamma' interp S g (DY.Literal.literalToBytes v) = _ at hl
        rw [hl]
        simp only [DY.Libsignal.Composed.Refinement.gLit0,
          DY.Libsignal.Composed.Refinement.concretizeLit, node,
          DY.Libsignal.Composed.Refinement.ofByteArray, List.length_map, Array.length_toList]
        exact hv_pos
      have hsuf_le := (hconcat_suf ps).length_le
      rw [List.length_append]
      change (gamma interp S g tail).length <
        (gamma' interp S g p).bytes.length +
          (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
      omega
    · rw [hp_eq] at hxp
      have hl := ms_pack_lit interp S g { lit := v }
      change gamma' interp S g (DY.Literal.literalToBytes v) = _ at hl
      rw [hl] at hxp
      simp only [DY.Libsignal.Composed.Refinement.gLit0,
        DY.Libsignal.Composed.Refinement.concretizeLit, node,
        List.flatMap_nil, List.mem_singleton] at hxp
      subst hxp
      refine Or.inr (Or.inr ⟨assumedInjectiveKg_lit { lit := v }, ?_⟩)
      simp only [DY.Libsignal.Composed.Refinement.ofByteArray, List.length_map, Array.length_toList]
      exact hv_lt8
    · exact concatPrefixes_memo_all_kg interp S g ps tail hps_tail x hxt

theorem serialize_pqxdh_extra_safeEntryKg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {extraLeaves : List (Nat × Nat × HwBytes)} {ptsN : List Bytes}
    {ls : DY.PersistentLocalState.LocalState PQXDHState} {ts sz : Nat}
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsz : sz ≠ 0) (hsk : ls.state.sk = randTerm ts sz)
    (hmem : (ts, sz, g.σ ts sz) ∈ extraLeaves) :
    ∀ x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo,
      SafeEntryKg extraLeaves ptsN x := by
  have hbool : ∀ b : Bool, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8 := by
    intro b p hp
    obtain ⟨ba, hszb, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp; subst hp
    exact ⟨ba, rfl, by omega, by omega⟩
  have hnat : ∀ n : Nat, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n,
      ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8 := by
    intro n
    induction n with
    | zero => intro p hp; rw [slowNat_serialize_zero] at hp; exact hbool false p hp
    | succ k ih =>
      intro p hp; rw [slowNat_serialize_succ, List.mem_append] at hp
      rcases hp with h | h
      · exact hbool true p h
      · exact ih p h
  intro x hx
  rw [serialize_local_pqxdh_eq_bridge] at hx
  have hps : ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize ls.participant ++
        ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize ls.state.kind.toBits.1 ++
          (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize ls.state.kind.toBits.2),
      ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8 := by
    intro p hp
    rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hn | rfl) | (hb1 | hb2)
    · exact hnat _ p hn
    · rcases hpart with h | h <;> rw [h]
      · exact ⟨"alice".toUTF8, rfl, by rw [alice_utf8_sizes.2]; omega, by rw [alice_utf8_sizes.2]; omega⟩
      · exact ⟨"bob".toUTF8, rfl, by rw [bob_utf8_sizes.2]; omega, by rw [bob_utf8_sizes.2]; omega⟩
    · exact hbool _ p hb1
    · exact hbool _ p hb2
  have hgam_sk : gamma' interp S g ls.state.sk = node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
    rw [hsk]
    have hr := ms_pack_random interp S g ⟨ts, sz⟩
    change gamma' interp S g (randTerm ts sz) = _ at hr
    rw [hr]; simp [DY.Libsignal.Composed.Refinement.gRandom,
      DY.Libsignal.Composed.Refinement.concretizeRandom, hsz, randTerm]
  rcases concatPrefixes_memo_all_kg interp S g _ ls.state.sk hps x hx with h1 | h2 | h3
  · rw [hgam_sk] at h1
    simp only [node, List.flatMap_nil, List.mem_singleton] at h1
    subst h1
    exact Or.inr (Or.inr (Or.inr ⟨(ts, sz, g.σ ts sz), hmem, rfl⟩))
  · have hgb : gamma interp S g ls.state.sk = g.σ ts sz := by unfold gamma; rw [hgam_sk]; rfl
    rw [hgb] at h2
    exact Or.inr (Or.inl ⟨h2.1, Or.inr (Or.inr ⟨(ts, sz, g.σ ts sz), hmem, h2.2.1, h2.2.2⟩)⟩)
  · exact Or.inr (Or.inl ⟨h3.1, Or.inl h3.2⟩)

/-! ## 4. Certified Real-Primitive DAG Walk (`SetupDag`, `Session1Dag`, `StB1Dag`, `Session2Dag`) -/

private def isLitOp (op : DagOp) (v : HwBytes) : Bool :=
  match op with | .lit x => decide (x = v) | _ => false

private def isRandOp (op : DagOp) (ts len : Nat) : Bool :=
  match op with | .rand t l => decide (t = ts) && decide (l = len) | _ => false

private def isConcatOp (op : DagOp) (l r : Nat) : Bool :=
  match op with | .concat x y => decide (x = l) && decide (y = r) | _ => false

private def isDhPkOp (op : DagOp) (s : Nat) : Bool :=
  match op with | .dhPk x => decide (x = s) | _ => false

private def isDhOp (op : DagOp) (a b : Nat) : Bool :=
  match op with | .dh x y => decide (x = a) && decide (y = b) | _ => false

private def isKdfOp (op : DagOp) (a b : Nat) : Bool :=
  match op with | .kdf x y => decide (x = a) && decide (y = b) | _ => false

private def isKemEncapOp (op : DagOp) (pk ent : Nat) : Bool :=
  match op with | .kemEncap p e => decide (p = pk) && decide (e = ent) | _ => false

private def isKemSSOp (op : DagOp) (pk ent : Nat) : Bool :=
  match op with | .kemSS p e => decide (p = pk) && decide (e = ent) | _ => false

private def isSymEncPtOp (op : DagOp) (ck iv ptTs : Nat) (pt : HwBytes) : Bool :=
  match op with
  | .symEncPt c i t p => decide (c = ck) && decide (i = iv) && decide (t = ptTs) && decide (p = pt)
  | _ => false

private def isTrWireOp (op : DagOp) (ver : UInt8) (rk : Nat) (cnt prev : UInt32)
    (ct pq : Nat) (addr : HwBytes) : Bool :=
  match op with
  | .trWire v r c p ct' pq' ad =>
    decide (v = ver) && decide (r = rk) && decide (c = cnt) && decide (p = prev) &&
    decide (ct' = ct) && decide (pq' = pq) && decide (ad = addr)
  | _ => false

private def checkDhRand (s1 pk1 s2 pk2 id ts1 ts2 : Nat) : Bool :=
  decide (id < dagSize) && decide (s1 < dagSize) && decide (s2 < dagSize) &&
  isDhOp (dagOp id) pk1 s2 &&
  isDhPkOp (dagOp pk1) s1 &&
  isDhPkOp (dagOp pk2) s2 &&
  isRandOp (dagOp s1) ts1 32 &&
  isRandOp (dagOp s2) ts2 32

private theorem isLitOp_eq {op : DagOp} {v : HwBytes} (h : isLitOp op v = true) : op = .lit v := by
  cases op <;> simp [isLitOp] at h; exact congrArg DagOp.lit h
private theorem isRandOp_eq {op : DagOp} {ts len : Nat} (h : isRandOp op ts len = true) : op = .rand ts len := by
  cases op <;> simp [isRandOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isConcatOp_eq {op : DagOp} {l r : Nat} (h : isConcatOp op l r = true) : op = .concat l r := by
  cases op <;> simp [isConcatOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isDhPkOp_eq {op : DagOp} {s : Nat} (h : isDhPkOp op s = true) : op = .dhPk s := by
  cases op <;> simp [isDhPkOp] at h; exact congrArg DagOp.dhPk h
private theorem isDhOp_eq {op : DagOp} {a b : Nat} (h : isDhOp op a b = true) : op = .dh a b := by
  cases op <;> simp [isDhOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isKdfOp_eq {op : DagOp} {a b : Nat} (h : isKdfOp op a b = true) : op = .kdf a b := by
  cases op <;> simp [isKdfOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isKemEncapOp_eq {op : DagOp} {pk ent : Nat} (h : isKemEncapOp op pk ent = true) : op = .kemEncap pk ent := by
  cases op <;> simp [isKemEncapOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isKemSSOp_eq {op : DagOp} {pk ent : Nat} (h : isKemSSOp op pk ent = true) : op = .kemSS pk ent := by
  cases op <;> simp [isKemSSOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
private theorem isSymEncPtOp_eq {op : DagOp} {ck iv ptTs : Nat} {pt : HwBytes}
    (h : isSymEncPtOp op ck iv ptTs pt = true) : op = .symEncPt ck iv ptTs pt := by
  cases op <;> simp [isSymEncPtOp] at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl
private theorem isTrWireOp_eq {op : DagOp} {ver : UInt8} {rk : Nat} {cnt prev : UInt32}
    {ct pq : Nat} {addr : HwBytes} (h : isTrWireOp op ver rk cnt prev ct pq addr = true) :
    op = .trWire ver rk cnt prev ct pq addr := by
  cases op <;> simp [isTrWireOp] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem termAtR_lit_b {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {ba : ByteArray} {id : Nat}
    (hok : (decide (id < dagSize) && isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray ba)) = true) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Literal.literalToBytes ba) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_lit dag_real_nodes_ok hok.1 (isLitOp_eq hok.2)

private theorem termAtR_strLit {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {s : String} {id : Nat}
    (hid : id < dagSize)
    (hop : isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode) = true) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtR_lit dag_real_nodes_ok hid (by rw [hs]; exact isLitOp_eq hop)

private theorem termAtR_rand_b {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {ts len id : Nat}
    (hsig : g.σ ts len = dagBytesReal id)
    (hok : (decide (id < dagSize) && isRandOp (dagOp id) ts len) = true) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (rnd ts len) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_rand dag_real_nodes_ok hok.1 (isRandOp_eq hok.2) hsig

private theorem termAtR_concat_b {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {a b : Bytes} {la rb id : Nat}
    (hok : (decide (id < dagSize) && isConcatOp (dagOp id) la rb) = true)
    (ha : TermAtR interp dagSize dagOp dagBytesReal S g pts a la)
    (hb : TermAtR interp dagSize dagOp dagBytesReal S g pts b rb) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat a b) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_concat dag_real_nodes_ok hok.1 (isConcatOp_eq hok.2) ha hb

private theorem termAtR_dhPk_b {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {sk : Bytes} {s id : Nat}
    (hok : (decide (id < dagSize) && isDhPkOp (dagOp id) s) = true)
    (hs : TermAtR interp dagSize dagOp dagBytesReal S g pts sk s) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk sk) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_dhPk hReal dag_real_nodes_ok hok.1 (isDhPkOp_eq hok.2) hs

private theorem termAtR_dh_b {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (rnd ts1 32) s1)
    (hp1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts1 32)) pk1)
    (hs2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (rnd ts2 32) s2)
    (hp2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) id := by
  unfold checkDhRand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hid, hs1_lt⟩, hs2_lt⟩, hd⟩, hpk1⟩, hpk2⟩, hr1⟩, hr2⟩ := hok
  exact termAtR_dh hReal dag_real_nodes_ok hid (isDhOp_eq hd) (isDhPkOp_eq hpk1) (isDhPkOp_eq hpk2)
    (randTerm_eq_dagShape dag_nodes_ok hs1_lt (isRandOp_eq hr1))
    (randTerm_eq_dagShape dag_nodes_ok hs2_lt (isRandOp_eq hr2))
    hs1 hp1 hs2 hp2

private theorem termAtR_kdf_b {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {salt ikm : Bytes} {s i id : Nat}
    (hok : (decide (id < dagSize) && isKdfOp (dagOp id) s i) = true)
    (hs : TermAtR interp dagSize dagOp dagBytesReal S g pts salt s)
    (hi : TermAtR interp dagSize dagOp dagBytesReal S g pts ikm i) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.KdfExtract.kdfExtract salt ikm) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_kdf hReal dag_real_nodes_ok hok.1 (isKdfOp_eq hok.2) hs hi

private theorem termAtR_kemEncap_b {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hok : (decide (id1 < dagSize) && isKemEncapOp (dagOp id1) p_id e_id &&
            decide (id2 < dagSize) && isKemSSOp (dagOp id2) p_id e_id) = true)
    (hp : TermAtR interp dagSize dagOp dagBytesReal S g pts pk p_id)
    (he : TermAtR interp dagSize dagOp dagBytesReal S g pts e e_id) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (kemEncap pk e).1 id1 ∧
      TermAtR interp dagSize dagOp dagBytesReal S g pts (kemEncap pk e).2 id2 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hid1, hop1⟩, hid2⟩, hop2⟩ := hok
  exact termAtR_kemEncap hReal dag_real_nodes_ok hid1 (isKemEncapOp_eq hop1) hid2 (isKemSSOp_eq hop2) hp he

private theorem termAtR_symEncPt_b {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {k iv : Bytes}
    {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hok : (decide (id < dagSize) && isSymEncPtOp (dagOp id) k_id iv_id ptTs ptBs &&
            decide (ptBs.length < 8)) = true)
    (hk : TermAtR interp dagSize dagOp dagBytesReal S g pts k k_id)
    (hiv : TermAtR interp dagSize dagOp dagBytesReal S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts) (hσ : g.σ ptTs 32 = ptBs) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hid, hop⟩, hlen⟩ := hok
  exact termAtR_symEncPt hReal dag_real_nodes_ok hid (isSymEncPtOp_eq hop) hk hiv hpt_mem hσ hlen

private theorem termAtR_trWire_b {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {rk ct pq : Bytes}
    {cnt prev : UInt32} {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hok : (decide (id < dagSize) && isTrWireOp (dagOp id) messageVersion rk_id cnt prev ct_id pq_id addr) = true)
    (hrk : TermAtR interp dagSize dagOp dagBytesReal S g pts rk rk_id)
    (hct : TermAtR interp dagSize dagOp dagBytesReal S g pts ct ct_id)
    (hpq : TermAtR interp dagSize dagOp dagBytesReal S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_trWire dag_real_nodes_ok hok.1 (isTrWireOp_eq hok.2) hrk hct hpq haddr

private theorem termAtR_opaque_b {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (hok : (decide (id < dagSize) && isLitOp (dagOp id) (dagBytesReal id)) = true)
    (hbs : gamma interp S g b = dagBytesReal id)
    (hsh : (gamma' interp S g b).shape = litOf (dagBytesReal id))
    (hsm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts b) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts b id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtR_of_opaque dag_real_nodes_ok hok.1 (isLitOp_eq hok.2) hbs hsh hsm

private theorem safeMemoR_rand_zero {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} (ts : Nat) :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (rnd ts 0) := by
  intro x hx
  unfold rnd at hx
  rw [ms_pack_random interp S g ⟨ts, 0⟩] at hx
  simp only [DY.Libsignal.Composed.Refinement.gRandom,
    DY.Libsignal.Composed.Refinement.concretizeRandom, ↓reduceIte, List.not_mem_nil] at hx

private theorem safeMemoR_spqrA2B {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts spqrA2B :=
  safeMemoR_lit_short (ba := ⟨#[DY.Spqr.Direction.a2b.toByte]⟩) (by decide)

private theorem safeMemoR_spqrB2A {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts spqrB2A :=
  safeMemoR_lit_short (ba := ⟨#[DY.Spqr.Direction.b2a.toByte]⟩) (by decide)

private theorem norm_dhPk (a : Bytes) : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
  dsimp only [DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk, DY.DiffieHellman.instCanDHBytes]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

private theorem agree_dhPk (pkSk sk : Bytes) : agree (dhPk pkSk) sk = DY.DiffieHellman.dh (dhPk pkSk) sk := by
  unfold agree; rw [norm_dhPk]

private theorem createChain_dhPk (rk pkSk sk : Bytes) :
    createChain rk (dhPk pkSk) sk = kdfRk rk (DY.DiffieHellman.dh (dhPk pkSk) sk) := by
  unfold createChain; rw [agree_dhPk]

private theorem bool_ser_false :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false = [litByte 0] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head false; exact heq

private theorem bool_ser_true :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true = [litByte 1] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head true; exact heq

/-- Extracts `dagShape id = dhPk (rnd ts 32)` and `pubBytes (gamma (rnd ts 32)) = dagBytesReal id`
from a `TermAtR` certificate on `dhPk (rnd ts 32)` at a `.dhPk` DAG node. -/
theorem dhPk_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {ts s id : Nat}
    (hid : id < dagSize) (_hs : s < dagSize)
    (hpk_eq : dagOp id = .dhPk s) (_hr_eq : dagOp s = .rand ts 32)
    (ht : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts 32)) id) :
    ∃ id' < dagSize,
      dagShape dagOp dagSize id' = dhPk (rnd ts 32) ∧
      pubBytes interp (gamma interp S g (rnd ts 32)) = dagBytesReal id' ∧
      (dagOp id').isAI = true := by
  have hg := ms_pack_dhPk interp S g ⟨rnd ts 32⟩
  change gamma' interp S g (dhPk (rnd ts 32)) = _ at hg
  have hpub : pubBytes interp (gamma interp S g (rnd ts 32)) = dagBytesReal id := by
    have h1 := ht.2.1; rw [hg] at h1; exact h1
  have hrnd : (gamma' interp S g (rnd ts 32)).shape = rnd ts 32 := by
    have hr := ms_pack_random interp S g ⟨ts, 32⟩
    change gamma' interp S g (rnd ts 32) = _ at hr
    rw [hr]
    simp [DY.Libsignal.Composed.Refinement.gRandom,
      DY.Libsignal.Composed.Refinement.concretizeRandom, node, rnd]
  have hsh : dagShape dagOp dagSize id = dhPk (rnd ts 32) := by
    have h2 := ht.2.2.1; rw [hg] at h2
    change dhPk (gamma' interp S g (rnd ts 32)).shape = dagShape dagOp dagSize id at h2
    rw [hrnd] at h2; exact h2.symm
  exact ⟨id, hid, hsh, hpub, by rw [hpk_eq]; rfl⟩

structure SetupDag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) : Prop where
  b0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 0) id_b0
  b1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 1) id_b1
  b2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 2) id_b2
  b3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 3) id_b3
  b5 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 5) id_b5
  discont : TermAtR interp dagSize dagOp dagBytesReal S g pts discontinuity id_discont
  zeroK : TermAtR interp dagSize dagOp dagBytesReal S g pts zeroKey id_zeroKey
  pqInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 1)) id_pqInfo1
  pqInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 2)) id_pqInfo2
  pqInfo3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 3)) id_pqInfo3
  wrInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)) id_wrInfo1
  wrInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)) id_wrInfo2
  wmkInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) id_wmkInfo1
  wmkInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) id_wmkInfo2
  wmkInfo3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) id_wmkInfo3
  ikA : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA id_ikA
  ikB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB id_ikB
  spkB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB id_spkB
  pqskB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB id_pqskB
  opkB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB id_opkB
  ikAPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_ikAPk
  ikBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB) id_ikBPk
  spkBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB) id_spkBPk
  opkBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB) id_opkBPk
  ikASer : TermAtR interp dagSize dagOp dagBytesReal S g pts (serializedIk (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA)) id_ikASer
  ikBSer : TermAtR interp dagSize dagOp dagBytesReal S g pts (serializedIk (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB)) id_ikBSer
  pqpkB : TermAtR interp dagSize dagOp dagBytesReal S g pts (kemPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB) id_pqpkB
  dh_spk_ikA : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.DiffieHellman.dh (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB) _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_dh_spkB_ikA
  secrets_sm : ∀ t ∈ storedSecretsOpk, SafeMemoR interp dagSize dagOp dagBytesReal S g pts t

theorem setupDag_of_fit {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hgsm : DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup iw.1 r S (gClean r cls)) :
    SetupDag iw.1 S (gClean r cls) pts := by
  have hReal : RealPrimsMatch iw.1 := hfit.1.2.2
  have hf := r_facts_of_fit hfit
  have hrandAt := setupRandomsAt_of_fit hfit
  have hs0 : (gClean r cls).σ 0 32 = dagBytes id_ikA := by
    rw [gClean_sigma_lt26 r cls (by decide)]
    have h : secretBytes r 0 = r.fresh 0 32 := by unfold secretBytes; rw [hrandAt]; rfl
    rw [← h, hf.sec0_eq]; decide +kernel
  have hs5 : (gClean r cls).σ 5 32 = dagBytes id_ikB := by
    rw [gClean_sigma_lt26 r cls (by decide)]
    have h : secretBytes r 1 = r.fresh 5 32 := by unfold secretBytes; rw [hrandAt]; rfl
    rw [← h, hf.sec1_eq]; decide +kernel
  have hs10 : (gClean r cls).σ 10 32 = dagBytes id_spkB := by
    rw [gClean_sigma_lt26 r cls (by decide)]
    have h : secretBytes r 2 = r.fresh 10 32 := by unfold secretBytes; rw [hrandAt]; rfl
    rw [← h, hf.sec2_eq]; decide +kernel
  have hs16 : (gClean r cls).σ 16 64 = dagBytes id_pqskB := by
    rw [gClean_sigma_lt26 r cls (by decide)]
    have h : secretBytes r 4 = r.fresh 16 64 := by unfold secretBytes; rw [hrandAt]; rfl
    rw [← h, hf.sec4_eq]; decide +kernel
  have hs22 : (gClean r cls).σ 22 32 = dagBytes id_opkB := by
    rw [gClean_sigma_lt26 r cls (by decide)]
    have h : secretBytes r 6 = r.fresh 22 32 := by unfold secretBytes; rw [hrandAt]; rfl
    rw [← h, hf.sec6_eq]; decide +kernel
  have tb0 := termAtR_lit_b (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (ba := ⟨#[0]⟩) (id := id_b0) (by decide +kernel)
  have tb1 := termAtR_lit_b (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (ba := ⟨#[1]⟩) (id := id_b1) (by decide +kernel)
  have tb2 := termAtR_lit_b (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (ba := ⟨#[2]⟩) (id := id_b2) (by decide +kernel)
  have tb3 := termAtR_lit_b (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (ba := ⟨#[3]⟩) (id := id_b3) (by decide +kernel)
  have tb5 := termAtR_lit_b (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (ba := ⟨#[5]⟩) (id := id_b5) (by decide +kernel)
  have tdisc : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts discontinuity id_discont :=
    termAtR_lit_b (by decide +kernel)
  have tzK : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts zeroKey id_zeroKey :=
    termAtR_lit_b (by decide +kernel)
  have tpql := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts)
    (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") (id := id_pqLabel) (by decide) (by decide +kernel)
  have twrl := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts)
    (s := "WhisperRatchet") (id := id_wrLabel) (by decide) (by decide +kernel)
  have twmkl := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts)
    (s := "WhisperMessageKeys") (id := id_wmkLabel) (by decide) (by decide +kernel)
  have talice := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts)
    (s := "alice") (id := id_alice) (by decide) (by decide +kernel)
  have tbob := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts)
    (s := "bob") (id := id_bob) (by decide) (by decide +kernel)
  have tpqi1 := termAtR_concat_b (id := id_pqInfo1) (by decide +kernel) tpql tb1
  have tpqi2 := termAtR_concat_b (id := id_pqInfo2) (by decide +kernel) tpql tb2
  have tpqi3 := termAtR_concat_b (id := id_pqInfo3) (by decide +kernel) tpql tb3
  have twri1 := termAtR_concat_b (id := id_wrInfo1) (by decide +kernel) twrl tb1
  have twri2 := termAtR_concat_b (id := id_wrInfo2) (by decide +kernel) twrl tb2
  have twmki1 := termAtR_concat_b (id := id_wmkInfo1) (by decide +kernel) twmkl tb1
  have twmki2 := termAtR_concat_b (id := id_wmkInfo2) (by decide +kernel) twmkl tb2
  have twmki3 := termAtR_concat_b (id := id_wmkInfo3) (by decide +kernel) twmkl tb3
  have tikA := termAtR_rand_b (interp := iw.1) (S := S) (pts := pts) (id := id_ikA) hs0 (by decide +kernel)
  have tikB := termAtR_rand_b (interp := iw.1) (S := S) (pts := pts) (id := id_ikB) hs5 (by decide +kernel)
  have tspkB := termAtR_rand_b (interp := iw.1) (S := S) (pts := pts) (id := id_spkB) hs10 (by decide +kernel)
  have tpqskB := termAtR_rand_b (interp := iw.1) (S := S) (pts := pts) (id := id_pqskB) hs16 (by decide +kernel)
  have topkB := termAtR_rand_b (interp := iw.1) (S := S) (pts := pts) (id := id_opkB) hs22 (by decide +kernel)
  have tikAPk := termAtR_dhPk_b hReal (id := id_ikAPk) (by decide +kernel) tikA
  have tikBPk := termAtR_dhPk_b hReal (id := id_ikBPk) (by decide +kernel) tikB
  have tspkBPk := termAtR_dhPk_b hReal (id := id_spkBPk) (by decide +kernel) tspkB
  have topkBPk := termAtR_dhPk_b hReal (id := id_opkBPk) (by decide +kernel) topkB
  have tikASer := termAtR_concat_b (id := id_ikASer) (by decide +kernel) tb5 tikAPk
  have tikBSer := termAtR_concat_b (id := id_ikBSer) (by decide +kernel) tb5 tikBPk
  have hpqpk_bs : gamma iw.1 S (gClean r cls) (kemPk pqskB) = dagBytes id_pqpkB := by
    have h6 : gamma iw.1 S (gClean r cls) (setupPublic r 6) = r.opaqueBytes (setupPublic r 6) :=
      hgsm.2.1 r.pqpkPubTerm (by simp)
    have hsp6 := (setupPublic_eqs hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.1
    have hw : w0.kyberPk = dagBytes id_pqpkB := by decide +kernel
    exact (congrArg (gamma iw.1 S (gClean r cls)) hsp6.symm).trans (h6.trans (hf.pub6_eq.trans hw))
  have hpqpk_sh : (gamma' iw.1 S (gClean r cls) (kemPk pqskB)).shape = litOf (dagBytes id_pqpkB) := by
    have hg := hpqpk_bs
    unfold gamma at hg; unfold gamma' at hg ⊢
    dsimp only [DY.PQKem.kemPk, DY.PQKem.instCanPQKemBytes] at hg ⊢
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
      (DY.Libsignal.Composed.Refinement.concretizeAll iw.1 S (gClean r cls))] at hg ⊢
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
      DY.Libsignal.Composed.Refinement.opaqueNode, node] at hg ⊢
    rw [hg]
  have tpqpkB := termAtR_opaque_b (id := id_pqpkB) (by decide +kernel)
    hpqpk_bs hpqpk_sh (safeMemoR_kemPk tpqskB.2.2.2)
  have tdh_spk_ikA := termAtR_dh_b hReal (id := id_dh_spkB_ikA) (by decide +kernel)
    tspkB tspkBPk tikA tikAPk
  have tsec0 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts
      (DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikA }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) id_sec_ikA := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, alice_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtR_concat_b (id := id_sec_ikA) (by decide +kernel) tb1
      (termAtR_concat_b (id := id_sec_ikA_7) (by decide +kernel) tb1
        (termAtR_concat_b (id := id_sec_ikA_6) (by decide +kernel) tb1
          (termAtR_concat_b (id := id_sec_ikA_5) (by decide +kernel) tb1
            (termAtR_concat_b (id := id_sec_ikA_4) (by decide +kernel) tb1
              (termAtR_concat_b (id := id_sec_ikA_3) (by decide +kernel) tb0
                (termAtR_concat_b (id := id_sec_ikA_2) (by decide +kernel) talice
                  (termAtR_concat_b (id := id_sec_ikA_1) (by decide +kernel) tb0
                    (termAtR_concat_b (id := id_sec_ikA_0) (by decide +kernel) tb0 tikA))))))))
  have tsec1 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts
      (DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) id_sec_ikB := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtR_concat_b (id := id_sec_ikB) (by decide +kernel) tb1
      (termAtR_concat_b (id := id_sec_ikB_5) (by decide +kernel) tb1
        (termAtR_concat_b (id := id_sec_ikB_4) (by decide +kernel) tb1
          (termAtR_concat_b (id := id_sec_ikB_3) (by decide +kernel) tb0
            (termAtR_concat_b (id := id_sec_ikB_2) (by decide +kernel) tbob
              (termAtR_concat_b (id := id_sec_ikB_1) (by decide +kernel) tb0
                (termAtR_concat_b (id := id_sec_ikB_0) (by decide +kernel) tb0 tikB))))))
  have tsec2 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts
      (DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) id_sec_spkB := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtR_concat_b (id := id_sec_spkB) (by decide +kernel) tb1
      (termAtR_concat_b (id := id_sec_spkB_5) (by decide +kernel) tb1
        (termAtR_concat_b (id := id_sec_spkB_4) (by decide +kernel) tb1
          (termAtR_concat_b (id := id_sec_spkB_3) (by decide +kernel) tb0
            (termAtR_concat_b (id := id_sec_spkB_2) (by decide +kernel) tbob
              (termAtR_concat_b (id := id_sec_spkB_1) (by decide +kernel) tb0
                (termAtR_concat_b (id := id_sec_spkB_0) (by decide +kernel) tb1 tspkB))))))
  have tsec3 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts
      (DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) id_sec_pqskB := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtR_concat_b (id := id_sec_pqskB) (by decide +kernel) tb1
      (termAtR_concat_b (id := id_sec_pqskB_5) (by decide +kernel) tb1
        (termAtR_concat_b (id := id_sec_pqskB_4) (by decide +kernel) tb1
          (termAtR_concat_b (id := id_sec_pqskB_3) (by decide +kernel) tb0
            (termAtR_concat_b (id := id_sec_pqskB_2) (by decide +kernel) tbob
              (termAtR_concat_b (id := id_sec_pqskB_1) (by decide +kernel) tb1
                (termAtR_concat_b (id := id_sec_pqskB_0) (by decide +kernel) tb0 tpqskB))))))
  have tsec4 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts
      (DY.Comparse.serialize (⟨"bob", { kind := .oneTimePrekey, sk := opkB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) id_sec_opkB := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtR_concat_b (id := id_sec_opkB) (by decide +kernel) tb1
      (termAtR_concat_b (id := id_sec_opkB_5) (by decide +kernel) tb1
        (termAtR_concat_b (id := id_sec_opkB_4) (by decide +kernel) tb1
          (termAtR_concat_b (id := id_sec_opkB_3) (by decide +kernel) tb0
            (termAtR_concat_b (id := id_sec_opkB_2) (by decide +kernel) tbob
              (termAtR_concat_b (id := id_sec_opkB_1) (by decide +kernel) tb1
                (termAtR_concat_b (id := id_sec_opkB_0) (by decide +kernel) tb1 topkB))))))
  have hsecs : ∀ t ∈ storedSecretsOpk, SafeMemoR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts t := by
    intro t ht
    simp only [storedSecretsOpk, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact tsec0.2.2.2
    · exact tsec1.2.2.2
    · exact tsec2.2.2.2
    · exact tsec3.2.2.2
    · exact tsec4.2.2.2
  exact ⟨tb0, tb1, tb2, tb3, tb5, tdisc, tzK,
    tpqi1, tpqi2, tpqi3, twri1, twri2, twmki1, twmki2, twmki3,
    tikA, tikB, tspkB, tpqskB, topkB,
    tikAPk, tikBPk, tspkBPk, topkBPk, tikASer, tikBSer, tpqpkB,
    tdh_spk_ikA, hsecs⟩

structure Session1Dag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (pts : List Bytes) : Prop where
  dhsA : TermAtR interp dagSize dagOp dagBytesReal S g pts dhsAOpk id_s1_dhsA
  ekPk : TermAtR interp dagSize dagOp dagBytesReal S g pts oOpk.ek id_s1_ekPk
  ekPk_raw : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd 26 32)) id_s1_ekPk
  dhsAPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk dhsAOpk) id_s1_dhsAPk
  ct : TermAtR interp dagSize dagOp dagBytesReal S g pts oOpk.ct id_s1_ct
  rk0 : TermAtR interp dagSize dagOp dagBytesReal S g pts keysOpk.rk id_s1_rk0
  ck0 : TermAtR interp dagSize dagOp dagBytesReal S g pts keysOpk.ck id_s1_ck0
  pqr : TermAtR interp dagSize dagOp dagBytesReal S g pts keysOpk.pqr id_s1_pqr
  st_rk : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0Opk.rk id_s1_st_rk
  st_cks : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0Opk.cks id_s1_st_cks
  st_sid : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0Opk.sid id_s1_st_sid
  nck0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA0Opk.cks).1 id_nck0
  seed0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA0Opk.cks).2 id_seed0
  salt0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (key0Clean cls) id_salt0
  salt0_opk : TermAtR interp dagSize dagOp dagBytesReal S g pts key0Opk id_salt0
  pqm0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (pqm0Clean cls) id_pqm0
  ct0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).ciphertext id_ct0
  wire0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).wire id_wire0
  mac0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).mac id_m0m_mac
  wmac0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (m0Clean cls) id_wmac0
  spqrA0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts stA0Opk.spqr
  spqrA1_sm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts (stA1Clean cls).spqr

theorem session1Dag_of_m0 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S)
    (sd : SetupDag interp S (gClean r cls) pts)
    (hcl0 : cls 0 = 0 ∨ cls 0 = 32 ∨ cls 0 = 64)
    (hpt0_mem : pt0Clean ∈ pts)
    (hm0 : gamma interp S (gClean r cls) (m0Clean cls) = p2.message) :
    Session1Dag interp S (gClean r cls) cls pts := by
  have hs26 : (gClean r cls).σ 26 32 = dagBytes id_s1_ek := by
    rw [gClean_sigma_26, ev0Coins_eq]; decide +kernel
  have hs27 : (gClean r cls).σ 27 32 = dagBytes id_s1_e := by
    rw [gClean_sigma_27, ev0KyberEnt_eq]; decide +kernel
  have hs28 : (gClean r cls).σ 28 32 = dagBytes id_s1_dhsA := by
    rw [gClean_sigma_28, ev0Coins_eq]; decide +kernel
  have tek := termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_s1_ek) hs26 (by decide +kernel)
  have te := termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_s1_e) hs27 (by decide +kernel)
  have tdhsA : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts dhsAOpk id_s1_dhsA :=
    termAtR_rand_b (pts := pts) (id := id_s1_dhsA) hs28 (by decide +kernel)
  have tekPk0 := termAtR_dhPk_b hReal (id := id_s1_ekPk) (by decide +kernel) tek
  have hek_eq : oOpk.ek = dhPk (rnd 26 32) := by
    dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [t4Opk_length]; rfl
  have tekPk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts oOpk.ek id_s1_ekPk :=
    hek_eq ▸ tekPk0
  have tdhsAPk := termAtR_dhPk_b hReal (id := id_s1_dhsAPk) (by decide +kernel) tdhsA
  have hkem := termAtR_kemEncap_b hReal (id1 := id_s1_ct) (id2 := id_s1_ss) (by decide +kernel) sd.pqpkB te
  have hct_eq : oOpk.ct = (kemEncap (kemPk pqskB) (rnd 27 32)).1 := by
    dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t4Opk_length]; rfl
  have tct : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts oOpk.ct id_s1_ct := hct_eq ▸ hkem.1
  have tss := hkem.2
  have hkeys_eq : keysOpk = pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (dhPk spkB) ikA)
      (DY.DiffieHellman.dh (dhPk ikB) (rnd 26 32))
      (DY.DiffieHellman.dh (dhPk spkB) (rnd 26 32))
      (some (DY.DiffieHellman.dh (dhPk opkB) (rnd 26 32)))
      (kemEncap (kemPk pqskB) (rnd 27 32)).2) := by
    dsimp only [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t4Opk_length]; dsimp only [Option.map]
    rw [agree_dhPk, agree_dhPk, agree_dhPk, agree_dhPk]; rfl
  have tdh2 := termAtR_dh_b hReal (id := id_s1_dh2) (by decide +kernel) sd.ikB sd.ikBPk tek tekPk0
  have tdh3 := termAtR_dh_b hReal (id := id_s1_dh3) (by decide +kernel) sd.spkB sd.spkBPk tek tekPk0
  have tdh4 := termAtR_dh_b hReal (id := id_s1_dh4) (by decide +kernel) sd.opkB sd.opkBPk tek tekPk0
  have tikm4 := termAtR_concat_b (id := id_s1_ikm4) (by decide +kernel) tdh4 tss
  have tikm3 := termAtR_concat_b (id := id_s1_ikm3) (by decide +kernel) tdh3 tikm4
  have tikm2 := termAtR_concat_b (id := id_s1_ikm2) (by decide +kernel) tdh2 tikm3
  have tikm1 := termAtR_concat_b (id := id_s1_ikm1) (by decide +kernel) sd.dh_spk_ikA tikm2
  have tikm := termAtR_concat_b (id := id_s1_ikm) (by decide +kernel) sd.discont tikm1
  have tprk := termAtR_kdf_b hReal (id := id_s1_prk) (by decide +kernel) sd.zeroK tikm
  have trk0_raw := termAtR_kdf_b hReal (id := id_s1_rk0) (by decide +kernel) tprk sd.pqInfo1
  have tcrk0 := termAtR_concat_b (id := id_s1_c_rk0) (by decide +kernel) trk0_raw sd.pqInfo2
  have tck0_raw := termAtR_kdf_b hReal (id := id_s1_ck0) (by decide +kernel) tprk tcrk0
  have tcck0 := termAtR_concat_b (id := id_s1_c_ck0) (by decide +kernel) tck0_raw sd.pqInfo3
  have tpqr_raw := termAtR_kdf_b hReal (id := id_s1_pqr) (by decide +kernel) tprk tcck0
  have trk0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keysOpk.rk id_s1_rk0 := hkeys_eq ▸ trk0_raw
  have tck0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keysOpk.ck id_s1_ck0 := hkeys_eq ▸ tck0_raw
  have tpqr : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keysOpk.pqr id_s1_pqr := hkeys_eq ▸ tpqr_raw
  have tdh_rat := termAtR_dh_b hReal (id := id_s1_dh_rat) (by decide +kernel) sd.spkB sd.spkBPk tdhsA tdhsAPk
  have trat_prk := termAtR_kdf_b hReal (id := id_s1_rat_prk) (by decide +kernel) trk0 tdh_rat
  have tst_rk_raw := termAtR_kdf_b hReal (id := id_s1_st_rk) (by decide +kernel) trat_prk sd.wrInfo1
  have tc_st_rk := termAtR_concat_b (id := id_s1_c_st_rk) (by decide +kernel) tst_rk_raw sd.wrInfo2
  have tst_cks_raw := termAtR_kdf_b hReal (id := id_s1_st_cks) (by decide +kernel) trat_prk tc_st_rk
  have hcc : createChain keysOpk.rk oOpk.spk dhsAOpk =
      kdfRk keysOpk.rk (DY.DiffieHellman.dh (dhPk spkB) dhsAOpk) :=
    createChain_dhPk keysOpk.rk spkB dhsAOpk
  have tst_rk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0Opk.rk id_s1_st_rk := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (createChain keysOpk.rk oOpk.spk dhsAOpk).1 id_s1_st_rk
    rw [hcc]; exact tst_rk_raw
  have tst_cks : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0Opk.cks id_s1_st_cks := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (createChain keysOpk.rk oOpk.spk dhsAOpk).2 id_s1_st_cks
    rw [hcc]; exact tst_cks_raw
  have tst_sid : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0Opk.sid id_s1_st_sid :=
    termAtR_concat_b (id := id_s1_st_sid) (by decide +kernel) tdhsAPk trk0
  have tnck0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (kdfCk stA0Opk.cks).1 id_nck0 :=
    termAtR_kdf_b hReal (id := id_nck0) (by decide +kernel) tst_cks sd.b2
  have tseed0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (kdfCk stA0Opk.cks).2 id_seed0 :=
    termAtR_kdf_b hReal (id := id_seed0) (by decide +kernel) tst_cks sd.b1
  have hcoins0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (coins0Clean cls) := by
    unfold coins0Clean
    rcases hcl0 with hc | hc | hc <;> rw [hc]
    · exact safeMemoR_rand_zero 36
    · exact (termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_coins0_32)
        (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel) (by decide +kernel)).2.2.2
    · exact (termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_coins0_64)
        (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel) (by decide +kernel)).2.2.2
  have hspqrA0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0Opk.spqr :=
    safeMemoR_spqrInit tpqr.2.2.2 safeMemoR_spqrA2B
  obtain ⟨hspqrA1_sm, hkey0_sm, hpqm0_sm⟩ := safeMemoR_spqrSend hspqrA0_sm hcoins0_sm
  have hkey0_bs : gamma interp S (gClean r cls) (key0Clean cls) = dagBytes id_salt0 := by
    rw [key0Clean_eq cls, ← Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace.spqrChainKey_keysOpk_eq,
        gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, tpqr.gamma_eq]
    unfold spqrA2B
    rw [Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]
    decide +kernel
  obtain ⟨hsh_k0, hsh_pqm0⟩ := spqrSend_shapesR interp S (gClean r cls) stA0Opk.spqr (coins0Clean cls)
  have tsalt0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (key0Clean cls) id_salt0 :=
    termAtR_opaque_b (id := id_salt0) (by decide +kernel)
      hkey0_bs (hsh_k0.trans (congrArg litOf hkey0_bs)) hkey0_sm
  have tsalt0_opk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts key0Opk id_salt0 :=
    key0Clean_eq cls ▸ tsalt0
  obtain ⟨hprk0, hck0, hc2_0, hmk0, hc3_0, hiv0, hcm1_0, hcm2_0, hhm0, hmac0⟩ := trow2_s0_ok
  obtain ⟨tm0_ck, tm0_mk, tm0_iv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3
    hprk0 hck0 hc2_0 hmk0 hc3_0 hiv0 tsalt0 tseed0
  have tct0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).ciphertext id_ct0 :=
    termAtR_symEncPt_b hReal (id := id_ct0) (ptBs := ev1InF) (by decide +kernel)
      tm0_ck tm0_iv hpt0_mem ((gClean_sigma_35 r cls 32).trans ev1In_eq)
  have hpqm0_bs : gamma interp S (gClean r cls) (pqm0Clean cls) = dagBytes id_pqm0 :=
    encMsg_pins_pqMsg_of_ct (st := stA0Opk) (coins := coins0Clean cls)
      (pq := key0Clean cls) (pt := pt0Clean)
      (rk₀ := dagBytes id_s1_dhsAPk) (addr₀ := aliceBobAddrBytes) (pqm₀ := dagBytes id_pqm0)
      (ct₀ := dagBytes id_ct0) (wire₀ := dagBytes id_wire0) (mac₀ := dagBytes id_m0m_mac)
      (hm0.trans wire0_append_mac0_eq_p2.symm)
      (by decide +kernel) tdhsAPk.2.1 tct0.2.1
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
      (by decide +kernel) (by decide +kernel)
  have tpqm0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (pqm0Clean cls) id_pqm0 :=
    termAtR_opaque_b (id := id_pqm0) (by decide +kernel)
      hpqm0_bs (hsh_pqm0.trans (congrArg litOf hpqm0_bs)) hpqm0_sm
  have twire0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).wire id_wire0 :=
    termAtR_trWire_b (id := id_wire0) (by decide +kernel) tdhsAPk tct0 tpqm0
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
  have tmac0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).mac id_m0m_mac :=
    termAtR_computeMac hReal dag_real_nodes_ok
      hcm1_0 hcm2_0 hhm0 hmac0 tm0_mk sd.ikASer sd.ikBSer twire0
  have twmac0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (m0Clean cls) id_wmac0 :=
    termAtR_concat_b (id := id_wmac0) (by decide +kernel) twire0 tmac0
  exact ⟨tdhsA, tekPk, tekPk0, tdhsAPk, tct, trk0, tck0, tpqr, tst_rk, tst_cks, tst_sid,
    tnck0, tseed0, tsalt0, tsalt0_opk, tpqm0, tct0, twire0, tmac0, twmac0,
    hspqrA0_sm, hspqrA1_sm⟩

structure StB1Dag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (pts : List Bytes) : Prop where
  dhsB1 : TermAtR interp dagSize dagOp dagBytesReal S g pts dhsB1Opk id_dhsB1
  dhsB1Pk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk dhsB1Opk) id_dhsB1Pk
  b1_rk : TermAtR interp dagSize dagOp dagBytesReal S g pts (stB1Clean cls).rk id_b1_rk
  b1_cks : TermAtR interp dagSize dagOp dagBytesReal S g pts (stB1Clean cls).cks id_b1_cks
  b1_sid_eq : (stB1Clean cls).sid = stA0Opk.sid
  cB'_ck_eq : cB'Opk.chainKey = (kdfCk stA0Opk.cks).1
  spqr_b1_sm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts (stB1Clean cls).spqr

theorem stB1Dag_of_s1 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S (gClean r cls) pts)
    (s1 : Session1Dag interp S (gClean r cls) cls pts) :
    StB1Dag interp S (gClean r cls) cls pts := by
  have hs42 : (gClean r cls).σ 42 32 = dagBytes id_dhsB1 := by
    rw [gClean_sigma_42, ev2Coins_eq]; decide +kernel
  have tdhsB1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts dhsB1Opk id_dhsB1 :=
    termAtR_rand_b (pts := pts) (id := id_dhsB1) hs42 (by decide +kernel)
  have tdhsB1Pk := termAtR_dhPk_b hReal (id := id_dhsB1Pk) (by decide +kernel) tdhsB1
  have tdh_b1 := termAtR_dh_b hReal (id := id_dh_b1) (by decide +kernel) s1.dhsA s1.dhsAPk tdhsB1 tdhsB1Pk
  have tb1_prk := termAtR_kdf_b hReal (id := id_b1_prk) (by decide +kernel) s1.st_rk tdh_b1
  have tb1_rk_raw := termAtR_kdf_b hReal (id := id_b1_rk) (by decide +kernel) tb1_prk sd.wrInfo1
  have tc_b1_rk := termAtR_concat_b (id := id_c_b1_rk) (by decide +kernel) tb1_rk_raw sd.wrInfo2
  have tb1_cks_raw := termAtR_kdf_b hReal (id := id_b1_cks) (by decide +kernel) tb1_prk tc_b1_rk
  have hrk1 : (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = stA0Opk.rk := by
    show (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1
    rw [createChain_comm keysOpk.rk dhsAOpk spkB]
  have hckr : (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2 = stA0Opk.cks := by
    show (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2 = (createChain keysOpk.rk (dhPk spkB) dhsAOpk).2
    rw [createChain_comm keysOpk.rk dhsAOpk spkB]
  have hcc_b1 : createChain stA0Opk.rk (dhPk dhsAOpk) dhsB1Opk =
      kdfRk stA0Opk.rk (DY.DiffieHellman.dh (dhPk dhsAOpk) dhsB1Opk) :=
    createChain_dhPk stA0Opk.rk dhsAOpk dhsB1Opk
  have tb1_rk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (stB1Clean cls).rk id_b1_rk := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).1 id_b1_rk
    rw [hrk1, hcc_b1]; exact tb1_rk_raw
  have tb1_cks : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (stB1Clean cls).cks id_b1_cks := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).2 id_b1_cks
    rw [hrk1, hcc_b1]; exact tb1_cks_raw
  have hb1_sid : (stB1Clean cls).sid = stA0Opk.sid := by
    change DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsAOpk)) keysOpk.rk = _
    rw [norm_dhPk]; rfl
  have hcB'_ck : cB'Opk.chainKey = (kdfCk stA0Opk.cks).1 := by
    change (kdfCk (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2).1 = _
    rw [hckr]
  have hspqr_b1 : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (stB1Clean cls).spqr :=
    safeMemoR_recvSt (safeMemoR_spqrInit s1.pqr.2.2.2 safeMemoR_spqrB2A) s1.pqm0.2.2.2
  exact ⟨tdhsB1, tdhsB1Pk, tb1_rk, tb1_cks, hb1_sid, hcB'_ck, hspqr_b1⟩

structure Session2Dag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (pts : List Bytes) : Prop where
  dhsA : TermAtR interp dagSize dagOp dagBytesReal S g pts dhsA2Clean id_s2_dhsA
  ekPk : TermAtR interp dagSize dagOp dagBytesReal S g pts o2Clean.ek id_s2_ekPk
  ekPk_raw : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd 52 32)) id_s2_ekPk
  dhsAPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk dhsA2Clean) id_s2_dhsAPk
  ct : TermAtR interp dagSize dagOp dagBytesReal S g pts o2Clean.ct id_s2_ct
  rk0 : TermAtR interp dagSize dagOp dagBytesReal S g pts keys2Clean.rk id_s2_rk0
  ck0 : TermAtR interp dagSize dagOp dagBytesReal S g pts keys2Clean.ck id_s2_ck0
  pqr : TermAtR interp dagSize dagOp dagBytesReal S g pts keys2Clean.pqr id_s2_pqr
  st_rk : TermAtR interp dagSize dagOp dagBytesReal S g pts stA2_0Clean.rk id_s2_st_rk
  st_cks : TermAtR interp dagSize dagOp dagBytesReal S g pts stA2_0Clean.cks id_s2_st_cks
  st_sid : TermAtR interp dagSize dagOp dagBytesReal S g pts stA2_0Clean.sid id_s2_st_sid
  nck1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA2_0Clean.cks).1 id_nck1
  seed1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA2_0Clean.cks).2 id_seed1
  salt1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (key1Clean cls) id_salt1
  salt1_opk : TermAtR interp dagSize dagOp dagBytesReal S g pts key1Opk id_salt1
  pqm1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (pqm1Clean cls) id_pqm1
  ct1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).ciphertext id_ct1
  wire1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).wire id_wire1
  mac1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).mac id_m1m_mac
  wmac1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (m1Clean cls) id_wmac1
  spqrA0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts stA2_0Clean.spqr
  spqrA1_sm : SafeMemoR interp dagSize dagOp dagBytesReal S g pts (stA2_1Clean cls).spqr

theorem session2Dag_of_m1 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S)
    (sd : SetupDag interp S (gClean r cls) pts)
    (hcl1 : cls 1 = 0 ∨ cls 1 = 32 ∨ cls 1 = 64)
    (hpt1_mem : pt1Clean ∈ pts)
    (hm1 : gamma interp S (gClean r cls) (m1Clean cls) = p5.message) :
    Session2Dag interp S (gClean r cls) cls pts := by
  have hs52 : (gClean r cls).σ 52 32 = dagBytes id_s2_ek := by
    rw [gClean_sigma_52, ev3Coins_eq]; decide +kernel
  have hs53 : (gClean r cls).σ 53 32 = dagBytes id_s2_e := by
    rw [gClean_sigma_53, ev3KyberEnt_eq]; decide +kernel
  have hs54 : (gClean r cls).σ 54 32 = dagBytes id_s2_dhsA := by
    rw [gClean_sigma_54, ev3Coins_eq]; decide +kernel
  have tek := termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_s2_ek) hs52 (by decide +kernel)
  have te := termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_s2_e) hs53 (by decide +kernel)
  have tdhsA : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts dhsA2Clean id_s2_dhsA :=
    termAtR_rand_b (pts := pts) (id := id_s2_dhsA) hs54 (by decide +kernel)
  have tekPk0 := termAtR_dhPk_b hReal (id := id_s2_ekPk) (by decide +kernel) tek
  have hek_eq : o2Clean.ek = dhPk (rnd 52 32) := by
    dsimp only [o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [t7Opk_length]; rfl
  have tekPk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o2Clean.ek id_s2_ekPk :=
    hek_eq ▸ tekPk0
  have tdhsAPk := termAtR_dhPk_b hReal (id := id_s2_dhsAPk) (by decide +kernel) tdhsA
  have hkem := termAtR_kemEncap_b hReal (id1 := id_s2_ct) (id2 := id_s2_ss) (by decide +kernel) sd.pqpkB te
  have hct_eq : o2Clean.ct = (kemEncap (kemPk pqskB) (rnd 53 32)).1 := by
    dsimp only [o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t7Opk_length]; rfl
  have tct : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o2Clean.ct id_s2_ct := hct_eq ▸ hkem.1
  have tss := hkem.2
  have hkeys_eq : keys2Clean = pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (dhPk spkB) ikA)
      (DY.DiffieHellman.dh (dhPk ikB) (rnd 52 32))
      (DY.DiffieHellman.dh (dhPk spkB) (rnd 52 32))
      (some (DY.DiffieHellman.dh (dhPk opkB) (rnd 52 32)))
      (kemEncap (kemPk pqskB) (rnd 53 32)).2) := by
    dsimp only [keys2Clean, o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t7Opk_length]; dsimp only [Option.map]
    rw [agree_dhPk, agree_dhPk, agree_dhPk, agree_dhPk]; rfl
  have tdh2 := termAtR_dh_b hReal (id := id_s2_dh2) (by decide +kernel) sd.ikB sd.ikBPk tek tekPk0
  have tdh3 := termAtR_dh_b hReal (id := id_s2_dh3) (by decide +kernel) sd.spkB sd.spkBPk tek tekPk0
  have tdh4 := termAtR_dh_b hReal (id := id_s2_dh4) (by decide +kernel) sd.opkB sd.opkBPk tek tekPk0
  have tikm4 := termAtR_concat_b (id := id_s2_ikm4) (by decide +kernel) tdh4 tss
  have tikm3 := termAtR_concat_b (id := id_s2_ikm3) (by decide +kernel) tdh3 tikm4
  have tikm2 := termAtR_concat_b (id := id_s2_ikm2) (by decide +kernel) tdh2 tikm3
  have tikm1 := termAtR_concat_b (id := id_s2_ikm1) (by decide +kernel) sd.dh_spk_ikA tikm2
  have tikm := termAtR_concat_b (id := id_s2_ikm) (by decide +kernel) sd.discont tikm1
  have tprk := termAtR_kdf_b hReal (id := id_s2_prk) (by decide +kernel) sd.zeroK tikm
  have trk0_raw := termAtR_kdf_b hReal (id := id_s2_rk0) (by decide +kernel) tprk sd.pqInfo1
  have tcrk0 := termAtR_concat_b (id := id_s2_c_rk0) (by decide +kernel) trk0_raw sd.pqInfo2
  have tck0_raw := termAtR_kdf_b hReal (id := id_s2_ck0) (by decide +kernel) tprk tcrk0
  have tcck0 := termAtR_concat_b (id := id_s2_c_ck0) (by decide +kernel) tck0_raw sd.pqInfo3
  have tpqr_raw := termAtR_kdf_b hReal (id := id_s2_pqr) (by decide +kernel) tprk tcck0
  have trk0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keys2Clean.rk id_s2_rk0 := hkeys_eq ▸ trk0_raw
  have tck0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keys2Clean.ck id_s2_ck0 := hkeys_eq ▸ tck0_raw
  have tpqr : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keys2Clean.pqr id_s2_pqr := hkeys_eq ▸ tpqr_raw
  have tdh_rat := termAtR_dh_b hReal (id := id_s2_dh_rat) (by decide +kernel) sd.spkB sd.spkBPk tdhsA tdhsAPk
  have trat_prk := termAtR_kdf_b hReal (id := id_s2_rat_prk) (by decide +kernel) trk0 tdh_rat
  have tst_rk_raw := termAtR_kdf_b hReal (id := id_s2_st_rk) (by decide +kernel) trat_prk sd.wrInfo1
  have tc_st_rk := termAtR_concat_b (id := id_s2_c_st_rk) (by decide +kernel) tst_rk_raw sd.wrInfo2
  have tst_cks_raw := termAtR_kdf_b hReal (id := id_s2_st_cks) (by decide +kernel) trat_prk tc_st_rk
  have hcc : createChain keys2Clean.rk o2Clean.spk dhsA2Clean =
      kdfRk keys2Clean.rk (DY.DiffieHellman.dh (dhPk spkB) dhsA2Clean) :=
    createChain_dhPk keys2Clean.rk spkB dhsA2Clean
  have tst_rk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA2_0Clean.rk id_s2_st_rk := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (createChain keys2Clean.rk o2Clean.spk dhsA2Clean).1 id_s2_st_rk
    rw [hcc]; exact tst_rk_raw
  have tst_cks : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA2_0Clean.cks id_s2_st_cks := by
    change TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (createChain keys2Clean.rk o2Clean.spk dhsA2Clean).2 id_s2_st_cks
    rw [hcc]; exact tst_cks_raw
  have tst_sid : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA2_0Clean.sid id_s2_st_sid :=
    termAtR_concat_b (id := id_s2_st_sid) (by decide +kernel) tdhsAPk trk0
  have tnck1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (kdfCk stA2_0Clean.cks).1 id_nck1 :=
    termAtR_kdf_b hReal (id := id_nck1) (by decide +kernel) tst_cks sd.b2
  have tseed1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (kdfCk stA2_0Clean.cks).2 id_seed1 :=
    termAtR_kdf_b hReal (id := id_seed1) (by decide +kernel) tst_cks sd.b1
  have hcoins1_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (coins1Clean cls) := by
    unfold coins1Clean
    rcases hcl1 with hc | hc | hc <;> rw [hc]
    · exact safeMemoR_rand_zero 62
    · exact (termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_coins1_32)
        (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel) (by decide +kernel)).2.2.2
    · exact (termAtR_rand_b (interp := interp) (S := S) (pts := pts) (id := id_coins1_64)
        (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel) (by decide +kernel)).2.2.2
  have hspqrA0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA2_0Clean.spqr :=
    safeMemoR_spqrInit tpqr.2.2.2 safeMemoR_spqrA2B
  obtain ⟨hspqrA1_sm, hkey1_sm, hpqm1_sm⟩ := safeMemoR_spqrSend hspqrA0_sm hcoins1_sm
  have hkey1_bs : gamma interp S (gClean r cls) (key1Clean cls) = dagBytes id_salt1 := by
    rw [key1Clean_eq cls]
    unfold key1Opk spqrA2B
    rw [gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, tpqr.gamma_eq,
        Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]
    decide +kernel
  obtain ⟨hsh_k1, hsh_pqm1⟩ := spqrSend_shapesR interp S (gClean r cls) stA2_0Clean.spqr (coins1Clean cls)
  have tsalt1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (key1Clean cls) id_salt1 :=
    termAtR_opaque_b (id := id_salt1) (by decide +kernel)
      hkey1_bs (hsh_k1.trans (congrArg litOf hkey1_bs)) hkey1_sm
  have tsalt1_opk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts key1Opk id_salt1 :=
    key1Clean_eq cls ▸ tsalt1
  obtain ⟨hprk1, hck1, hc2_1, hmk1, hc3_1, hiv1, hcm1_1, hcm2_1, hhm1, hmac1⟩ := trow5_s1_ok
  obtain ⟨tm1_ck, tm1_mk, tm1_iv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3
    hprk1 hck1 hc2_1 hmk1 hc3_1 hiv1 tsalt1 tseed1
  have tct1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).ciphertext id_ct1 :=
    termAtR_symEncPt_b hReal (id := id_ct1) (ptBs := ev4InF) (by decide +kernel)
      tm1_ck tm1_iv hpt1_mem ((gClean_sigma_61 r cls 32).trans ev4In_eq)
  have hpqm1_bs : gamma interp S (gClean r cls) (pqm1Clean cls) = dagBytes id_pqm1 :=
    encMsg_pins_pqMsg_of_ct (st := stA2_0Clean) (coins := coins1Clean cls)
      (pq := key1Clean cls) (pt := pt1Clean)
      (rk₀ := dagBytes id_s2_dhsAPk) (addr₀ := aliceBobAddrBytes) (pqm₀ := dagBytes id_pqm1)
      (ct₀ := dagBytes id_ct1) (wire₀ := dagBytes id_wire1) (mac₀ := dagBytes id_m1m_mac)
      (hm1.trans wire1_append_mac1_eq_p5.symm)
      (by decide +kernel) tdhsAPk.2.1 tct1.2.1
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
      (by decide +kernel) (by decide +kernel)
  have tpqm1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (pqm1Clean cls) id_pqm1 :=
    termAtR_opaque_b (id := id_pqm1) (by decide +kernel)
      hpqm1_bs (hsh_pqm1.trans (congrArg litOf hpqm1_bs)) hpqm1_sm
  have twire1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).wire id_wire1 :=
    termAtR_trWire_b (id := id_wire1) (by decide +kernel) tdhsAPk tct1 tpqm1
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
  have tmac1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean).mac id_m1m_mac :=
    termAtR_computeMac hReal dag_real_nodes_ok
      hcm1_1 hcm2_1 hhm1 hmac1 tm1_mk sd.ikASer sd.ikBSer twire1
  have twmac1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (m1Clean cls) id_wmac1 :=
    termAtR_concat_b (id := id_wmac1) (by decide +kernel) twire1 tmac1
  exact ⟨tdhsA, tekPk, tekPk0, tdhsAPk, tct, trk0, tck0, tpqr, tst_rk, tst_cks, tst_sid,
    tnck1, tseed1, tsalt1, tsalt1_opk, tpqm1, tct1, twire1, tmac1, twmac1,
    hspqrA0_sm, hspqrA1_sm⟩

/-- Trial-row `SafeMemoR` expansion helper (mirrors `MemoCheck.safeMemoR_of_trialRowOk`). -/
theorem safeMemoR_of_trialRowOk {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {salt seed pIk mIk wire : Bytes} {pIk_id mIk_id wire_id : Nat} {row : TrialRow}
    (sd : SetupDag interp S g pts)
    (hok : TrialRowOk pIk_id mIk_id wire_id row)
    (hsalt : TermAtR interp dagSize dagOp dagBytesReal S g pts salt row.salt)
    (hseed : TermAtR interp dagSize dagOp dagBytesReal S g pts seed row.seed)
    (hpIk : TermAtR interp dagSize dagOp dagBytesReal S g pts pIk pIk_id)
    (hmIk : TermAtR interp dagSize dagOp dagBytesReal S g pts mIk mIk_id)
    (hwire : TermAtR interp dagSize dagOp dagBytesReal S g pts wire wire_id) :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).cipherKey ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).macKey ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).iv ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts
      (computeMac (trMsgKeys salt seed).macKey pIk mIk wire) := by
  obtain ⟨hprk, hck, hc2, hmk, hc3, hiv, hcm1, hcm2, hhm, hmac⟩ := hok
  obtain ⟨tck, tmk, tiv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3
    hprk hck hc2 hmk hc3 hiv hsalt hseed
  have tmac := termAtR_computeMac hReal dag_real_nodes_ok
    hcm1 hcm2 hhm hmac tmk hpIk hmIk hwire
  exact ⟨tck.2.2.2, tmk.2.2.2, tiv.2.2.2, tmac.2.2.2⟩

/-- `SafeMemo2R` + `ShiftTermReady P` for every proxy root of a stored `LocalState TRState`,
combined with `serialize_localTR_memo` to yield `SafeEntryKg` directly on `shiftLocalTR 26 18 ls`. -/
theorem safeEntryKg_shiftLocalTR
    {interp : ExternInterpretation} {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hc : ExternContractsHoldKeygen interp)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        (gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 b) = dagBytesReal id ∧
      (dagOp id).isAI = true)
    (hp_party : ls.participant = "alice" ∨ ls.participant = "bob")
    (hp_peer : ls.state.peer = "alice" ∨ ls.state.peer = "bob")
    (hspqr : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.spqr ∧
      ShiftTermReady P ls.state.spqr)
    (hcore : ∀ u ∈ [ls.state.myIk, ls.state.peerIk, ls.state.rk,
                     ls.state.dhs, ls.state.cks, ls.state.sid],
      SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 u ∧
      ShiftTermReady P u)
    (hrecv : ∀ c ∈ ls.state.recv,
      (SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 c.ratchetKey ∧
       ShiftTermReady P c.ratchetKey) ∧
      (SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 c.chainKey ∧
       ShiftTermReady P c.chainKey))
    (hlast : ls.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 g0)
        (DY.Comparse.serialize (shiftLocalTR 26 18 ls))).memo,
      SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z := by
  let interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
  let S0 := bridgeSem interp keygenSetup
  let SN := realOpaqueSem interp
  let gN := shiftGhost keygenSetup 26 18 g0
  have hbool_sm : ∀ (b : Bool) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b →
      SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 pts0 u := by
    intro b u hu
    obtain ⟨ba, hszb, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hu; subst hu
    exact safeMemoR_lit_short (by omega)
  have hnat_sm : ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 pts0 u := by
    intro n; induction n with
    | zero => intro u hu; rw [slowNat_serialize_zero] at hu; exact hbool_sm false u hu
    | succ k ih =>
      intro u hu; rw [slowNat_serialize_succ, List.mem_append] at hu
      rcases hu with h | h
      · exact hbool_sm true u h
      · exact ih u h
  have hstr_sm : ∀ (s : String), s = "alice" ∨ s = "bob" →
      ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s,
      SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 pts0 u := by
    intro s hs u hu; rw [slowString_serialize_eq, List.mem_append] at hu
    rcases hu with h | h
    · exact hnat_sm s.utf8ByteSize u h
    · rw [List.mem_singleton] at h; subst h
      rcases hs with rfl | rfl
      · exact safeMemoR_lit_short (by rw [alice_utf8_sizes.2]; omega)
      · exact safeMemoR_lit_short (by rw [bob_utf8_sizes.2]; omega)
  have hu32_sm : ∀ (x : UInt32) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x →
      SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 pts0 u := by
    intro x u hu
    obtain ⟨ba, hszb, hser⟩ := uint32_serialize_singleton x
    rw [hser, List.mem_singleton] at hu; subst hu
    exact safeMemoR_lit_short (by omega)
  intro z hz
  rcases serialize_localTR_memo interp SN gN (shiftLocalTR 26 18 ls) hz with
    ⟨rN, hrN, hmrN⟩ | ⟨hnai, hsuf⟩
  · rw [trStateProxyRoots_shiftLocalTR] at hrN
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hrN
    have hu_ok : SafeMemo2R interp' dagSize dagOp dagBytesReal S0 g0 pts0 u ∧ ShiftTermReady P u := by
      unfold trStateProxyRoots at hu
      have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
        unfold stateAnchorPair; rw [hlast]
      rw [hanchor] at hu; dsimp only at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact ⟨safeMemoR_toSafeMemo2R (hbool_sm true u h1), shiftTermReady_bool_ser true u h1⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hbool_sm false u h2), shiftTermReady_bool_ser false u h2⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hstr_sm ls.participant hp_party u h3),
          shiftTermReady_slowString_ser ls.participant u h3⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hstr_sm ls.state.peer hp_peer u h4),
          shiftTermReady_slowString_ser ls.state.peer u h4⟩
      · rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hu32_sm ls.state.ns u h6), shiftTermReady_uint32_ser ls.state.ns u h6⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hu32_sm ls.state.pn u h7), shiftTermReady_uint32_ser ls.state.pn u h7⟩
      · subst h8; exact ⟨safeMemoR_toSafeMemo2R (hcore _ (by simp)).1, (hcore _ (by simp)).2⟩
      · exact ⟨safeMemoR_toSafeMemo2R (hnat_sm ls.state.rIdx u h9), shiftTermReady_slowNat_ser ls.state.rIdx u h9⟩
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact ⟨safeMemoR_toSafeMemo2R hspqr.1, hspqr.2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (safeMemoR_lit_short (ba := ByteArray.empty) (by decide)),
            shiftTermReady_lit ByteArray.empty⟩
        · have hc_mem : cLast ∈ ls.state.recv := List.mem_of_getLast? hlast
          exact ⟨safeMemoR_toSafeMemo2R (hrecv cLast hc_mem).2.1, (hrecv cLast hc_mem).2.2⟩
        · exact ⟨(safeMemo2R_recvTail (interp := interp') (dagSize := dagSize) (opOf := dagOp)
            (bytesOf := dagBytesReal) (S := S0) (g := g0) (pts := pts0) hrIdx).1,
            shiftTermReady_recvTailTerm cLast⟩
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact ⟨safeMemoR_toSafeMemo2R (hrecv c hc_mem).1.1, (hrecv c hc_mem).1.2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hrecv c hc_mem).2.1, (hrecv c hc_mem).2.2⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hu32_sm c.index u hidx), shiftTermReady_uint32_ser c.index u hidx⟩
        · exact ⟨safeMemoR_toSafeMemo2R (hnat_sm c.rIdx u hridx), shiftTermReady_slowNat_ser c.rIdx u hridx⟩
    exact safeEntryKg_of_shiftTermReady hc h11 h16 h17 hP_dag hu_ok.1 hu_ok.2 z hmrN
  · -- Anchor suffix case: `stateAnchorPair (shiftLocalTR 26 18 ls)` ends with `[0x01#8, 0x00#8]`!
    have hlastN : (shiftLocalTR 26 18 ls).state.recv.getLast? = some (shiftRecvChain 26 18 cLast) := by
      dsimp only [shiftLocalTR,
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftTRState,
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftDRState]
      rw [List.getLast?_map, hlast]; rfl
    have hanchorN : stateAnchorPair (shiftLocalTR 26 18 ls) =
        ((shiftRecvChain 26 18 cLast).chainKey, recvTailTerm (shiftRecvChain 26 18 cLast)) := by
      unfold stateAnchorPair; rw [hlastN]
    rw [hanchorN] at hsuf
    have h0100 : [0x01#8, 0x00#8] <:+ gamma interp SN gN (recvTailTerm (shiftRecvChain 26 18 cLast)) :=
      (safeMemo2R_recvTail (interp := interp) (dagSize := dagSize) (opOf := dagOp)
        (bytesOf := dagBytesReal) (S := SN) (g := gN) (pts := [])
        (c := shiftRecvChain 26 18 cLast) hrIdx).2
    exact Or.inr (Or.inl ⟨hnai, Or.inr (Or.inl (h0100.trans ((List.suffix_append _ _).trans hsuf)))⟩)

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag
