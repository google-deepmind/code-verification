/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Call-3 `+Δ` shift helpers (`ExtraLeavesDisjoint`, `DhKeysDisjoint`, `ShiftTermOk`, `DhFlipKeysOk`,
and `t9Clean` post-setup `PQXDHState` absence) for `N39SignalMessageVersionLowNibbleMask.Nodes`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk
   lit litByte parseTrSignalMsg spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup VisEntry assumedInjective
   concretizeAll gamma gamma' litOf node ofByteArray opaqueNode plaintextTerms prefixTerms
   principalTerms randTerm setupTrace spqrKeyNode storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot ExternContractsHoldCli RealPrimsMatch)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup RecvCollisionOnKeygen ReselectCollisionOnKeygen
   keygenLrKyberSeed realOpaqueSem)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (c1PtFast ck0_23209 cksA0_23209 cksA1_23209 cksB1_23209 cipherKey0_23209 ct0_23209 dhsAPub_23209
   dhsBPub_23209 discontinuityBytes ekAPub_23209 hbSetup ikAPub_23209 ikBPub_23209 iv0_23209
   localWhisperMessageKeysBytes mac1_23209 pqr_23209 pqMsg1_23209 pqxdhLabelBytes prk0_23209
   rk0_23209 rkA0_23209 rkB1_23209 rngDhsFast rngEkFast salt1_23209 seed0_23209 spkBPub_23209
   spqrA0_23209 spqrA1_23209 spqrA2BBytes spqrB0_23209 spqrB1_23209 spqrB2ABytes spqrIdx1Bytes
   utf8HwBytes whisperRatchetBytes wire1_23209 zeroSaltBytes)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (cert_gClean_lens gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1 gamma_gClean23209_pks
   gamma_gClean23209_rands noSkippedKeys_t9Clean plaintextTerms_visClean5 sendTerms_visClean5
   ssClean5 storedSecrets_t9Clean storedStates_t9Clean t8Clean t9Clean visClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (body3Fast_n39 ct3Fast_n39 dhsBFast_23209 mac3Fast_n39 msgMut3_23209
   not_recvCollisionOn_tMut3_clean5_23209_real pq3Fast_n39 rngMsg39_eq_dhsBFast tMut3_23209
   wMut3_23209 wire3Fast_n39)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_litOf gamma'_literalToBytes
   gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real
   gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz hmacSha256Fast x25519DhBytesFast
   x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (t6Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (t7Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq cBPure cBPure_chainKey_eq dhsBPure encMsg1Pure encSig1Pure key0Pure
   o1Pure pqMsg1Pure stA0Pure stA0Pure_rk_comm stA1Pure stB0'Pure stB00Pure stB1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (at?_append_other_eq encTrCl length_append_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (bobTr0)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq uint32_serialize_singleton view_pack_none x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt bobSt0 encMsg encSig encSt ratchetState)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized dhNormalized_concat dhNormalized_dhPk dhNormalized_lit dhNormalized_randTerm
   dhNormalized_trWire shiftGhost shiftSafe_trWire shiftTerm transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (ShiftTraceRel)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe TraceShiftSafe macLenOk_litOf strictShiftSafe_concat
   strictShiftSafe_dhPk strictShiftSafe_lit strictShiftSafe_randTerm_of_ge18)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesKg shiftPqxdhSerNameBytes shiftUtf8HwBytes
   ofByteArray_toUTF8_eq_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd (
  DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
  dhFlipKeysOk_concat dhFlipKeysOk_createChain dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1
  dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap
  dhFlipKeysOk_kemPk dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_litOf dhFlipKeysOk_pqxdhIkm
  dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk dhFlipKeysOk_spqrChainKey
  dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSendMsg dhFlipKeysOk_spqrSendSt
  dhFlipKeysOk_sym dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys
  dhFlipKeysOk_trStateProxyRoots dhFlipKeysOk_trWire shiftTermOk_agree_of_transparent
  shiftTermOk_computeMac shiftTermOk_concat shiftTermOk_createChain_of_transparent
  shiftTermOk_dhPk shiftTermOk_hkdfBlock1 shiftTermOk_hkdfBlock2 shiftTermOk_hmac
  shiftTermOk_kdfCk shiftTermOk_kemEncap shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit
  shiftTermOk_litOf shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ge18
  shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk shiftTermOk_spqrChainKey
  shiftTermOk_spqrInit shiftTermOk_spqrRecvSt shiftTermOk_spqrSendMsg shiftTermOk_spqrSendSt
  shiftTermOk_sym shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys shiftTermOk_trStateProxyRoots
  shiftTermOk_trWireMsg
)

/-! ## 1. `t9Clean` Post-Setup `PQXDHState` Absence & `tMut3_23209` Basic Properties -/

theorem no_pqxdh_post_t9Clean (cl₁ : Nat) :
    ∀ i, 22 ≤ i → (t9Clean cl₁).getLocalStateAt PQXDHState i = none := by
  intro i hi
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((t9Clean cl₁).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by
    rw [h]; rfl
  unfold t9Clean t8Clean t7Clean bobTr0 t6Clean encTrCl t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length t4 (by rw [t4_length]; omega)

theorem dhNormalized_tMut3_23209 : DhNormalized tMut3_23209 := by
  unfold tMut3_23209 wMut3_23209
  rw [dhNormalized_concat]
  refine ⟨?_, dhNormalized_lit _⟩
  change DhNormalized
    ({ version := 0, senderRatchetKey := dhPk (tRnd 24 32), counter := 1, previousCounter := 0,
       ciphertext := litOf ct3Fast_n39, pqRatchet := litOf pq3Fast_n39,
       encodingVariation := DY.TrWire.canonicalVariation } :
      DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
  rw [dhNormalized_trWire, dhNormalized_dhPk]
  exact ⟨dhNormalized_randTerm 24 32, dhNormalized_lit _, dhNormalized_lit _⟩

theorem strictShiftSafe_tMut3_23209 : StrictShiftSafe tMut3_23209 := by
  unfold tMut3_23209
  rw [strictShiftSafe_concat]
  refine ⟨fun i ks g => ?_, strictShiftSafe_lit _⟩
  unfold wMut3_23209
  change BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.ShiftSafe i ks g
    ({ version := 0, senderRatchetKey := dhPk (tRnd 24 32), counter := 1, previousCounter := 0,
       ciphertext := litOf ct3Fast_n39, pqRatchet := litOf pq3Fast_n39,
       encodingVariation := DY.TrWire.canonicalVariation } :
      DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
  rw [shiftSafe_trWire]
  exact ⟨(strictShiftSafe_dhPk.mpr (strictShiftSafe_randTerm_of_ge18 (by decide))) i ks g,
    (strictShiftSafe_lit _) i ks g, (strictShiftSafe_lit _) i ks g⟩

theorem parseTrSignalMsg_tMut3_23209 : parseTrSignalMsg tMut3_23209 = some msgMut3_23209 := by
  have hm : (litOf mac3Fast_n39).length = DY.Trunc.trunc8Length := by
    rw [show litOf mac3Fast_n39 = DY.Literal.literalToBytes ⟨(mac3Fast_n39.map UInt8.ofBitVec).toArray⟩ from rfl,
        DY.Literal.length_literalToBytes]
    decide +kernel
  have hl : (DY.Concat.concat wMut3_23209 (litOf mac3Fast_n39)).length - DY.Trunc.trunc8Length =
      wMut3_23209.length := by simp [DY.Concat.length_concat, hm]
  unfold tMut3_23209 parseTrSignalMsg
  simp only [hl, DY.Concat.split_concat]
  unfold wMut3_23209
  simp only [bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

theorem macLenOk_msgMut3_23209 : MacLenOk msgMut3_23209.mac :=
  macLenOk_litOf mac3Fast_n39

/-! ## 2. Structural `ShiftTermOk` & `DhFlipKeysOk` on `tMut3_23209` and `t9Clean 64` Prefix Terms -/

def n39DhKeys : List DY.Bytes :=
  [tRnd 0 32, tRnd 5 32, tRnd 10 32, tRnd 22 32, tRnd 24 32, tRnd 38 32]

private theorem dhFlipKeysOk_createChain_dhPk {P : DY.Bytes → Prop} {rk k sk : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (hk : DhFlipKeysOk P k) (hsk : DhFlipKeysOk P sk)
    (hk_in : P k) (hsk_in : P sk) :
    DhFlipKeysOk P (createChain rk (dhPk k) sk).1 ∧
    DhFlipKeysOk P (createChain rk (dhPk k) sk).2 :=
  let hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk hk hsk hk_in hsk_in)
  ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
   dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

theorem n39_shiftTermOk_all :
    ShiftTermOk tMut3_23209 ∧
    (∀ u ∈ [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) ∧
    ShiftTermOk (tRnd 31 32) := by
  have hr0 : ShiftTermOk (tRnd 0 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hr5 : ShiftTermOk (tRnd 5 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hr10 : ShiftTermOk (tRnd 10 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hr22 : ShiftTermOk (tRnd 22 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr23 : ShiftTermOk (tRnd 23 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr24 : ShiftTermOk (tRnd 24 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr31 : ShiftTermOk (tRnd 31 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr32 : ShiftTermOk (tRnd 32 64) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr38 : ShiftTermOk (tRnd 38 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpk0 := shiftTermOk_dhPk hr0
  have hpk5 := shiftTermOk_dhPk hr5
  have hpk10 := shiftTermOk_dhPk hr10
  have hpk22 : ShiftTermOk o1Pure.ek := shiftTermOk_dhPk hr22
  have hpk24 := shiftTermOk_dhPk hr24
  have hserA : ShiftTermOk stA0Pure.myIk := shiftTermOk_serializedIk hpk0
  have hserB : ShiftTermOk stA0Pure.peerIk := shiftTermOk_serializedIk hpk5
  have hct0 : ShiftTermOk o1Pure.ct := shiftTermOk_kemEncap shiftTermOk_kemPk_16 hr23
  have hss0 : ShiftTermOk (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 :=
    shiftTermOk_kemSS shiftTermOk_kemPk_16 hr23
  have hdh1 := shiftTermOk_agree_of_transparent hpk10 hr0
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh2 := shiftTermOk_agree_of_transparent hpk5 hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh3 := shiftTermOk_agree_of_transparent hpk10 hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hkeys := shiftTermOk_pqxdhKdf (shiftTermOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss0)
  have hrk0 : ShiftTermOk o1Pure.keys.rk := hkeys.1
  have hck0 : ShiftTermOk o1Pure.keys.ck := hkeys.2.1
  have hpqr0 : ShiftTermOk o1Pure.keys.pqr := hkeys.2.2
  have hchA0 := shiftTermOk_createChain_of_transparent hrk0 hpk10 hr24
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hstA0_rk : ShiftTermOk stA0Pure.rk := hchA0.1
  have hstA0_cks : ShiftTermOk stA0Pure.cks := hchA0.2
  have hstA0_sid : ShiftTermOk stA0Pure.sid := shiftTermOk_concat hpk24 hrk0
  have hstA0_spqr : ShiftTermOk stA0Pure.spqr := shiftTermOk_spqrInit hpqr0 (shiftTermOk_lit _)
  have hkey0 : ShiftTermOk key0Pure :=
    shiftTermOk_spqrChainKey hpqr0 (shiftTermOk_lit _) (shiftTermOk_lit _)
  have hpqm1 : ShiftTermOk (pqMsg1Pure 64) := shiftTermOk_spqrSendMsg hstA0_spqr hr32
  have hspqrA1 : ShiftTermOk (stA1Pure 64).spqr := shiftTermOk_spqrSendSt hstA0_spqr hr32
  have hstA1_cks : ShiftTermOk (stA1Pure 64).cks := (shiftTermOk_kdfCk hstA0_cks).1
  have hseed1 : ShiftTermOk (kdfCk stA0Pure.cks).2 := (shiftTermOk_kdfCk hstA0_cks).2
  have hmk1 := shiftTermOk_trMsgKeys hkey0 hseed1
  have hct1 : ShiftTermOk (encSig1Pure 64).2.ciphertext := shiftTermOk_sym hmk1.1 hmk1.2.2 hr31
  have hwire1 : ShiftTermOk (encSig1Pure 64).2.wire :=
    shiftTermOk_trHonestWireMsg 0 0 hpk24 hct1 hpqm1
  have hmac1 : ShiftTermOk (encSig1Pure 64).2.mac :=
    shiftTermOk_computeMac hmk1.2.1 hserA hserB hwire1
  have henc1 : ShiftTermOk (encMsg1Pure 64) := shiftTermOk_concat hwire1 hmac1
  have hdhBob := shiftTermOk_agree_of_transparent hpk24 hr38
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hstBPrk := shiftTermOk_hmac hstA0_rk hdhBob
  have hstB1_rk : ShiftTermOk (stB1Pure 64).rk := by
    have heq : (stB1Pure 64).rk =
        hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
          (lit "WhisperRatchet") := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
    rw [heq]; exact shiftTermOk_hkdfBlock1 hstBPrk (shiftTermOk_lit _)
  have hstB1_cks : ShiftTermOk (stB1Pure 64).cks := by
    have heq : (stB1Pure 64).cks =
        hkdfBlock2 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
          (lit "WhisperRatchet") := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
    rw [heq]; exact shiftTermOk_hkdfBlock2 hstBPrk (shiftTermOk_lit _)
  have hstB1_sid : ShiftTermOk (stB1Pure 64).sid := by
    have heq : (stB1Pure 64).sid = stA0Pure.sid := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0, stA0Pure, aliceSt, encSig]
      rw [x25519Key_dhPk_eq]
    rw [heq]; exact hstA0_sid
  have hspqrB1 : ShiftTermOk (stB1Pure 64).spqr :=
    shiftTermOk_spqrRecvSt (shiftTermOk_spqrInit hpqr0 (shiftTermOk_lit _)) hpqm1
  have hmut : ShiftTermOk tMut3_23209 :=
    shiftTermOk_concat (shiftTermOk_trWireMsg 0 1 0 _ hpk24 (shiftTermOk_litOf _) (shiftTermOk_litOf _))
      (shiftTermOk_litOf _)
  refine ⟨hmut, fun u hu => ?_, fun ls hls => ?_, hr31⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hpk22
    · exact hct0
    · exact henc1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · exact shiftTermOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid
        hstA0_spqr (fun c hc => by
          dsimp only [stA0Pure, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpk10, hck0⟩)
    · exact shiftTermOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid
        hspqrA1 (fun c hc => by
          dsimp only [stA1Pure, encSt, stA0Pure, aliceSt] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpk10, hck0⟩)
    · exact shiftTermOk_trStateProxyRoots _ hserB hserA hstB1_rk hr38 hstB1_cks hstB1_sid
        hspqrB1 (fun c hc => by
          dsimp only [stB1Pure] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpk24, cB'Pure_chainKey_eq 64 ▸ hstA1_cks⟩)

theorem n39_dhFlipKeysOk_all :
    DhFlipKeysOk (· ∈ n39DhKeys) tMut3_23209 ∧
    (∀ u ∈ [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], DhFlipKeysOk (· ∈ n39DhKeys) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ n39DhKeys) r) ∧
    DhFlipKeysOk (· ∈ n39DhKeys) (tRnd 31 32) := by
  let P : DY.Bytes → Prop := (· ∈ n39DhKeys)
  have hP0 : P (tRnd 0 32) := by simp [P, n39DhKeys]
  have hP5 : P (tRnd 5 32) := by simp [P, n39DhKeys]
  have hP10 : P (tRnd 10 32) := by simp [P, n39DhKeys]
  have hP22 : P (tRnd 22 32) := by simp [P, n39DhKeys]
  have hP24 : P (tRnd 24 32) := by simp [P, n39DhKeys]
  have hP38 : P (tRnd 38 32) := by simp [P, n39DhKeys]
  have hr0 := dhFlipKeysOk_randTerm P 0 32
  have hr5 := dhFlipKeysOk_randTerm P 5 32
  have hr10 := dhFlipKeysOk_randTerm P 10 32
  have hr16 := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hr24 := dhFlipKeysOk_randTerm P 24 32
  have hr31 := dhFlipKeysOk_randTerm P 31 32
  have hr32 := dhFlipKeysOk_randTerm P 32 64
  have hr38 := dhFlipKeysOk_randTerm P 38 32
  have hpk0 := dhFlipKeysOk_dhPk.mpr hr0
  have hpk5 := dhFlipKeysOk_dhPk.mpr hr5
  have hpk10 := dhFlipKeysOk_dhPk.mpr hr10
  have hpk22 : DhFlipKeysOk P o1Pure.ek := dhFlipKeysOk_dhPk.mpr hr22
  have hpk24 := dhFlipKeysOk_dhPk.mpr hr24
  have hserA : DhFlipKeysOk P stA0Pure.myIk := dhFlipKeysOk_serializedIk hpk0
  have hserB : DhFlipKeysOk P stA0Pure.peerIk := dhFlipKeysOk_serializedIk hpk5
  have hct0 : DhFlipKeysOk P o1Pure.ct :=
    dhFlipKeysOk_kemEncap.mpr ⟨dhFlipKeysOk_kemPk.mpr hr16, hr23⟩
  have hss0 : DhFlipKeysOk P (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 :=
    dhFlipKeysOk_kemSS.mpr ⟨dhFlipKeysOk_kemPk.mpr hr16, hr23⟩
  have hdh1 := dhFlipKeysOk_agree_dhPk hr10 hr0 hP10 hP0
  have hdh2 := dhFlipKeysOk_agree_dhPk hr5 hr22 hP5 hP22
  have hdh3 := dhFlipKeysOk_agree_dhPk hr10 hr22 hP10 hP22
  have hkeys := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss0)
  have hrk0 : DhFlipKeysOk P o1Pure.keys.rk := hkeys.1
  have hck0 : DhFlipKeysOk P o1Pure.keys.ck := hkeys.2.1
  have hpqr0 : DhFlipKeysOk P o1Pure.keys.pqr := hkeys.2.2
  have hchA0 := dhFlipKeysOk_createChain_dhPk hrk0 hr10 hr24 hP10 hP24
  have hstA0_rk : DhFlipKeysOk P stA0Pure.rk := hchA0.1
  have hstA0_cks : DhFlipKeysOk P stA0Pure.cks := hchA0.2
  have hstA0_sid : DhFlipKeysOk P stA0Pure.sid := dhFlipKeysOk_concat.mpr ⟨hpk24, hrk0⟩
  have hstA0_spqr : DhFlipKeysOk P stA0Pure.spqr :=
    dhFlipKeysOk_spqrInit.mpr ⟨hpqr0, dhFlipKeysOk_lit P _⟩
  have hkey0 : DhFlipKeysOk P key0Pure :=
    dhFlipKeysOk_spqrChainKey.mpr ⟨hpqr0, dhFlipKeysOk_lit P _, dhFlipKeysOk_lit P _⟩
  have hpqm1 : DhFlipKeysOk P (pqMsg1Pure 64) := dhFlipKeysOk_spqrSendMsg.mpr ⟨hstA0_spqr, hr32⟩
  have hspqrA1 : DhFlipKeysOk P (stA1Pure 64).spqr := dhFlipKeysOk_spqrSendSt.mpr ⟨hstA0_spqr, hr32⟩
  have hstA1_cks : DhFlipKeysOk P (stA1Pure 64).cks := (dhFlipKeysOk_kdfCk hstA0_cks).1
  have hseed1 : DhFlipKeysOk P (kdfCk stA0Pure.cks).2 := (dhFlipKeysOk_kdfCk hstA0_cks).2
  have hmk1 := dhFlipKeysOk_trMsgKeys hkey0 hseed1
  have hct1 : DhFlipKeysOk P (encSig1Pure 64).2.ciphertext :=
    dhFlipKeysOk_sym.mpr ⟨hmk1.1, hmk1.2.2, hr31⟩
  have hwire1 : DhFlipKeysOk P (encSig1Pure 64).2.wire :=
    dhFlipKeysOk_trHonestWireMsg 0 0 hpk24 hct1 hpqm1
  have hmac1 : DhFlipKeysOk P (encSig1Pure 64).2.mac :=
    dhFlipKeysOk_computeMac hmk1.2.1 hserA hserB hwire1
  have henc1 : DhFlipKeysOk P (encMsg1Pure 64) := dhFlipKeysOk_concat.mpr ⟨hwire1, hmac1⟩
  have hdhBob := dhFlipKeysOk_agree_dhPk hr24 hr38 hP24 hP38
  have hstBPrk := dhFlipKeysOk_hmac hstA0_rk hdhBob
  have hstB1_rk : DhFlipKeysOk P (stB1Pure 64).rk := by
    have heq : (stB1Pure 64).rk =
        hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
          (lit "WhisperRatchet") := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
    rw [heq]; exact dhFlipKeysOk_hkdfBlock1 hstBPrk (dhFlipKeysOk_lit P _)
  have hstB1_cks : DhFlipKeysOk P (stB1Pure 64).cks := by
    have heq : (stB1Pure 64).cks =
        hkdfBlock2 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
          (lit "WhisperRatchet") := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
    rw [heq]; exact dhFlipKeysOk_hkdfBlock2 hstBPrk (dhFlipKeysOk_lit P _)
  have hstB1_sid : DhFlipKeysOk P (stB1Pure 64).sid := by
    have heq : (stB1Pure 64).sid = stA0Pure.sid := by
      dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0, stA0Pure, aliceSt, encSig]
      rw [x25519Key_dhPk_eq]
    rw [heq]; exact hstA0_sid
  have hspqrB1 : DhFlipKeysOk P (stB1Pure 64).spqr :=
    dhFlipKeysOk_spqrRecvSt.mpr ⟨dhFlipKeysOk_spqrInit.mpr ⟨hpqr0, dhFlipKeysOk_lit P _⟩, hpqm1⟩
  have hmut : DhFlipKeysOk P tMut3_23209 := by
    let xMut : DY.TrWire.TrWireMsg.SubF DY.Bytes :=
      { version := 0, senderRatchetKey := dhPk (tRnd 24 32), counter := 1, previousCounter := 0,
        ciphertext := litOf ct3Fast_n39, pqRatchet := litOf pq3Fast_n39,
        encodingVariation := DY.TrWire.canonicalVariation }
    exact dhFlipKeysOk_concat.mpr
      ⟨(dhFlipKeysOk_trWire (x := xMut)).mpr ⟨hpk24, dhFlipKeysOk_litOf P _, dhFlipKeysOk_litOf P _⟩,
       dhFlipKeysOk_litOf P _⟩
  refine ⟨hmut, fun u hu => ?_, fun ls hls => ?_, hr31⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hpk22
    · exact hct0
    · exact henc1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid
        hstA0_spqr (fun c hc => by
          dsimp only [stA0Pure, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpk10, hck0⟩)
    · exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid
        hspqrA1 (fun c hc => by
          dsimp only [stA1Pure, encSt, stA0Pure, aliceSt] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpk10, hck0⟩)
    · exact dhFlipKeysOk_trStateProxyRoots _ hserB hserA hstB1_rk hr38 hstB1_cks hstB1_sid
        hspqrB1 (fun c hc => by
          dsimp only [stB1Pure] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpk24, cB'Pure_chainKey_eq 64 ▸ hstA1_cks⟩)

/-! ## 3. Pre-Evaluated 32B/64B Concrete Literals & Kernel Disjointness Certificate -/

section HexElab
open Lean (Expr MetaM mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (b : UInt8) : MetaM Nat := do
  let n := b.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then return n - '0'.toNat
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then return n - 'a'.toNat + 10
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then return n - 'A'.toNat + 10
  else Lean.throwError "invalid ASCII hex byte 0x{String.ofList (Nat.toDigits 16 n)}"

private meta def mkBVExpr (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

private meta def mkByteListFromHex (s : String) : MetaM Expr := do
  let arr := s.toByteArray
  if arr.size % 2 != 0 then
    Lean.throwError "hex string has odd byte length {arr.size}"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi ← hexNib (arr.get! (2 * revIdx))
    let lo ← hexNib (arr.get! (2 * revIdx + 1))
    let v := 16 * hi + lo
    acc := mkApp3 (mkConst ``List.cons [0]) bv8 (mkBVExpr 8 v) acc
  return acc

end HexElab

local elab "fast_hex_chunks " "[" chunks:str,* "]" : term => do
  let strs := chunks.getElems.map (·.getString)
  mkByteListFromHex (String.join strs.toList)

private def lit_ikAPk : HwBytes :=
  fast_hex_chunks ["5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"]
private def lit_ikBPk : HwBytes :=
  fast_hex_chunks ["f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"]
private def lit_spkBPk : HwBytes :=
  fast_hex_chunks ["b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418"]
private def lit_ekPk : HwBytes :=
  fast_hex_chunks ["abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"]
private def lit_dhsAPk : HwBytes :=
  fast_hex_chunks ["5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f"]
private def lit_dhsBPk : HwBytes :=
  fast_hex_chunks ["2a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d"]
private def lit_dh1 : HwBytes :=
  fast_hex_chunks ["3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"]
private def lit_dh2 : HwBytes :=
  fast_hex_chunks ["f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"]
private def lit_dh3 : HwBytes :=
  fast_hex_chunks ["e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"]
private def lit_dhInit : HwBytes :=
  fast_hex_chunks ["bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"]
private def lit_dhBob : HwBytes :=
  fast_hex_chunks ["66c79f88b6622a6b4a83e9063fa8a3141961f892ac6c28d6dc01328b428fdc1e"]
private def lit_pqPrk : HwBytes :=
  fast_hex_chunks ["df22c6d90579e0b6f64356e92e9b97e615f4c77c2db228a08086b084735919ec"]
private def lit_keysRk : HwBytes :=
  fast_hex_chunks ["c9867e503508b4317faa250aa37c459e313e499c98c85d1d2318627c4c11ee61"]
private def lit_keysCk : HwBytes :=
  fast_hex_chunks ["afe3ec712c7be76332a6ee0e121f627de6b02413755fbb4eb658890286734de4"]
private def lit_keysPqr : HwBytes :=
  fast_hex_chunks ["11fbe377121d346ca0aa42921730668ad439dab3714f4cddf20e3fcbd7c7b14d"]
private def lit_stA0Prk : HwBytes :=
  fast_hex_chunks ["6a39c68352a485dbfb9541f7981809ba81e505b1de78c7db829c799613542924"]
private def lit_stA0Rk : HwBytes :=
  fast_hex_chunks ["caae2ddc4d9aaf42a3cdf07bab027081abd97ad6d5eafc0e9583d65b489b1e18"]
private def lit_stA0Cks : HwBytes :=
  fast_hex_chunks ["9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc"]
private def lit_salt1 : HwBytes :=
  fast_hex_chunks ["b5399b213211f1887f0fc58535e076775aaff1299a418283e187a9a71ac6a7dc"]
private def lit_seed1 : HwBytes :=
  fast_hex_chunks ["647cea47b1c88e32f2318fb54476be410a8706b28f5bd283c56a3ead784f068f"]
private def lit_stA1Cks : HwBytes :=
  fast_hex_chunks ["83c22513f90874f63c938adb838fb9c1b94d83bdf5090dda0c683d2c241f6e2a"]
private def lit_stBPrk : HwBytes :=
  fast_hex_chunks ["de7f64c00a2012b245ee1f512d25168a65365edbd8c548acc9baa9311d97b462"]
private def lit_rkB1 : HwBytes :=
  fast_hex_chunks ["5e9590021ee499ad8dad40d18fc249677828dc7ea38c4ced48356fdabb2f5ea8"]
private def lit_cksB1 : HwBytes :=
  fast_hex_chunks ["7a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da885423"]
private def lit_tg40_prk : HwBytes :=
  fast_hex_chunks ["ec28fc9669c7c6802346d9bdd33f6fcf16817b4f3bccb85fb9834ec145287bfd"]
private def lit_tg40_ck : HwBytes :=
  fast_hex_chunks ["51aaae6665a2fd428bd89dc92b29916b03ad4f38199fab5a1691ad1f93d85c67"]
private def lit_tg40_mk : HwBytes :=
  fast_hex_chunks ["1403bc82778fd9489def4369b2b2a42e1ebab71399687b024763c897eb8606fa"]
private def lit_tg40_iv : HwBytes :=
  fast_hex_chunks ["26c36f73891a0a3f76eedbcb357acab7cc068a029ba94ca63b29bf0d6567b87a"]
private def lit_tg40_fmac : HwBytes :=
  fast_hex_chunks ["e92926fbc7cfaa3908dab8c124fc8f6edcc5d9bbf8d1aa9003979973c3281970"]
private def lit_wire1 : HwBytes := fast_hex_chunks [
  "440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210",
  "fca4e87c39d39d1f29f41085ec2a6c7c2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf9",
  "8b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"
]

private theorem eq_ikAPk : ikAPub_23209 = lit_ikAPk := eq_of_beq (by rfl_kernel)
private theorem eq_ikBPk : ikBPub_23209 = lit_ikBPk := eq_of_beq (by rfl_kernel)
private theorem eq_spkBPk : spkBPub_23209 = lit_spkBPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekPk : ekAPub_23209 = lit_ekPk := eq_of_beq (by rfl_kernel)
private theorem eq_dhsAPk : dhsAPub_23209 = lit_dhsAPk := eq_of_beq (by rfl_kernel)
private theorem eq_dhsBPk : x25519PubBytesFast dhsBFast_23209 = lit_dhsBPk := eq_of_beq (by rfl_kernel)
private theorem eq_dh1 : x25519DhBytesFast hbSetup.aliceId lit_spkBPk = lit_dh1 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_dh2 : x25519DhBytesFast rngEkFast lit_ikBPk = lit_dh2 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_dh3 : x25519DhBytesFast rngEkFast lit_spkBPk = lit_dh3 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_dhInit : x25519DhBytesFast rngDhsFast lit_spkBPk = lit_dhInit :=
  eq_of_beq (by rfl_kernel)
private theorem eq_dhBob : x25519DhBytesFast dhsBFast_23209 lit_dhsAPk = lit_dhBob :=
  eq_of_beq (by rfl_kernel)
private theorem eq_pqPrk :
    hmacSha256Fast zeroSaltBytes
      (discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0)))) = lit_pqPrk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_keysRk :
    hmacSha256Fast lit_pqPrk (pqxdhLabelBytes ++ [0x01#8]) = lit_keysRk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_keysCk :
    hmacSha256Fast lit_pqPrk (lit_keysRk ++ (pqxdhLabelBytes ++ [0x02#8])) = lit_keysCk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_keysPqr :
    hmacSha256Fast lit_pqPrk (lit_keysCk ++ (pqxdhLabelBytes ++ [0x03#8])) = lit_keysPqr :=
  eq_of_beq (by rfl_kernel)
private theorem eq_stA0Prk : hmacSha256Fast lit_keysRk lit_dhInit = lit_stA0Prk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_stA0Rk :
    hmacSha256Fast lit_stA0Prk (whisperRatchetBytes ++ [0x01#8]) = lit_stA0Rk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_stA0Cks :
    hmacSha256Fast lit_stA0Prk (lit_stA0Rk ++ (whisperRatchetBytes ++ [0x02#8])) = lit_stA0Cks :=
  eq_of_beq (by rfl_kernel)
private theorem eq_seed1 : hmacSha256Fast lit_stA0Cks [0x01#8] = lit_seed1 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_stA1Cks : hmacSha256Fast lit_stA0Cks [0x02#8] = lit_stA1Cks :=
  eq_of_beq (by rfl_kernel)
private theorem eq_prk0_23209 : prk0_23209 = lit_pqPrk := by
  unfold prk0_23209 Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.candPrk0
  dsimp only
  rw [show x25519PubBytesFast hbSetup.bobId = ikBPub_23209 from rfl,
      show x25519PubBytesFast hbSetup.spk = spkBPub_23209 from rfl,
      eq_ikBPk, eq_spkBPk, eq_dh1, eq_dh2, eq_dh3, eq_pqPrk]
private theorem eq_salt1 : salt1_23209 = lit_salt1 := by
  have hpqr : pqr_23209 = lit_keysPqr := by
    unfold pqr_23209 Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
    simp only [forceListBV8_eq, eq_prk0_23209, eq_keysRk, eq_keysCk, eq_keysPqr]
  unfold salt1_23209 Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.candSalt
  change DY.Libsignal.Composed.Refinement.spqrKeyBytes
    (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast pqr_23209 spqrA2BBytes spqrIdx1Bytes) =
    lit_salt1
  rw [hpqr]
  exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_prk : hmacSha256Fast lit_salt1 lit_seed1 = lit_tg40_prk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_tg40_ck :
    hmacSha256Fast lit_tg40_prk (localWhisperMessageKeysBytes ++ [0x01#8]) = lit_tg40_ck :=
  eq_of_beq (by rfl_kernel)
private theorem eq_tg40_mk :
    hmacSha256Fast lit_tg40_prk (lit_tg40_ck ++ (localWhisperMessageKeysBytes ++ [0x02#8])) =
      lit_tg40_mk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_tg40_iv :
    hmacSha256Fast lit_tg40_prk (lit_tg40_mk ++ (localWhisperMessageKeysBytes ++ [0x03#8])) =
      lit_tg40_iv :=
  eq_of_beq (by rfl_kernel)
private theorem eq_wire1 : wire1_23209 = lit_wire1 := eq_of_beq (by rfl_kernel)
private theorem eq_tg40_fmac :
    hmacSha256Fast lit_tg40_mk ((0x05#8 :: lit_ikAPk) ++ ((0x05#8 :: lit_ikBPk) ++ lit_wire1)) =
      lit_tg40_fmac :=
  eq_of_beq (by rfl_kernel)
private theorem eq_stBPrk : hmacSha256Fast lit_stA0Rk lit_dhBob = lit_stBPrk :=
  eq_of_beq (by rfl_kernel)
private theorem eq_rkB1 :
    hmacSha256Fast lit_stBPrk (whisperRatchetBytes ++ [0x01#8]) = lit_rkB1 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_cksB1 :
    hmacSha256Fast lit_stBPrk (lit_rkB1 ++ (whisperRatchetBytes ++ [0x02#8])) = lit_cksB1 :=
  eq_of_beq (by rfl_kernel)
private theorem eq_ck0_23209 : ck0_23209 = lit_keysCk := by
  unfold ck0_23209 Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
  simp only [forceListBV8_eq, eq_prk0_23209, eq_keysRk, eq_keysCk]
private theorem eq_rk0_23209 : rk0_23209 = lit_keysRk := by
  unfold rk0_23209 Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
  simp only [eq_prk0_23209, eq_keysRk]
private theorem eq_pqr_23209 : pqr_23209 = lit_keysPqr := by
  unfold pqr_23209 Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
  simp only [forceListBV8_eq, eq_prk0_23209, eq_keysRk, eq_keysCk, eq_keysPqr]
private theorem eq_rkA0_23209 : rkA0_23209 = lit_stA0Rk := by
  unfold rkA0_23209 Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.dhRatchetA_23209
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
  simp only [eq_rk0_23209, eq_spkBPk, eq_dhInit, eq_stA0Prk, eq_stA0Rk]
private theorem eq_cksA0_23209 : cksA0_23209 = lit_stA0Cks := by
  unfold cksA0_23209 Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.dhRatchetA_23209
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
  simp only [forceListBV8_eq, eq_rk0_23209, eq_spkBPk, eq_dhInit, eq_stA0Prk, eq_stA0Rk, eq_stA0Cks]
private theorem eq_cksA1_23209 : cksA1_23209 = lit_stA1Cks := by
  unfold cksA1_23209; rw [eq_cksA0_23209, eq_stA1Cks]

private def pk39Bytes : List HwBytes :=
  [lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk, lit_dhsBPk]

private def concrete39Lit : List HwBytes :=
  [hbSetup.aliceId, hbSetup.bobId, hbSetup.spk, fillFresh 16 64,
   rngEkFast, compKyberE0, rngDhsFast, mlkemSeed0, dhsBFast_23209,
   discontinuityBytes, compKyberSs0,
   lit_dh1, lit_dh2, lit_dh3, lit_dhInit, lit_dhBob,
   lit_dh3 ++ compKyberSs0, lit_dhsAPk ++ lit_keysRk,
   lit_pqPrk, lit_keysRk, lit_keysCk, lit_keysPqr,
   lit_stA0Prk, lit_stA0Rk, lit_stA0Cks,
   lit_salt1, lit_seed1, lit_stA1Cks,
   lit_tg40_prk, lit_tg40_ck, lit_tg40_mk, lit_tg40_iv, lit_tg40_fmac,
   lit_stBPrk, lit_rkB1, lit_cksB1]

private def concrete39AllLit : List HwBytes := pk39Bytes ++ concrete39Lit

private def anchor39Keys : List HwBytes :=
  [lit_keysCk, lit_stA1Cks, hbSetup.aliceId, hbSetup.bobId, hbSetup.spk, fillFresh 16 64]

private def inj39Bytes : List HwBytes := pk39Bytes ++ [rngDhsFast]

private def isInfixBool (needle hay : HwBytes) : Bool :=
  (List.range (hay.length + 1)).any fun i => (hay.drop i).take needle.length == needle

private theorem not_isInfix_of_bool {needle hay : HwBytes}
    (h : isInfixBool needle hay = false) : ¬ List.IsInfix needle hay := by
  rintro ⟨s, t, hst⟩
  have hlt : s.length < hay.length + 1 := by
    have hl := congrArg List.length hst
    simp only [List.length_append] at hl; omega
  have hmem : s.length ∈ List.range (hay.length + 1) := List.mem_range.mpr hlt
  have hfalse : ((hay.drop s.length).take needle.length == needle) = false :=
    Bool.eq_false_iff.mpr (List.any_eq_false.mp h s.length hmem)
  have hhit : (hay.drop s.length).take needle.length = needle := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  rw [hhit, beq_self_eq_true] at hfalse
  cases hfalse

private theorem not_isSuffix_of_not_isInfix {a b c : HwBytes}
    (h : ¬ List.IsInfix a c) : ¬ List.IsSuffix (a ++ b) c := by
  rintro ⟨pre, hpre⟩
  exact h ⟨pre, b, by simpa [List.append_assoc] using hpre⟩

private def checkExtra39Bool (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  -- Every extra leaf has length 32 or 64 and contains a non-ASCII byte (≥ 128)
  (extraLeaves.all fun e =>
    ((e.2.2.length == 32) || (e.2.2.length == 64)) &&
    (e.2.2.any fun b => decide (128 ≤ b.toNat))) &&
  -- Disjoint from all concrete 32B/64B literals (including `pk39Bytes`)
  (extraLeaves.all fun e => concrete39AllLit.all fun b => e.2.2 != b) &&
  -- No anchor key (`ck0`, `cksA1`, setup secrets) is an infix of any extra leaf
  (extraLeaves.all fun e => anchor39Keys.all fun a => !isInfixBool a e.2.2) &&
  -- Pairwise non-suffix among extra leaves
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  -- Extra leaves have length ≠ 1 and ≠ "alice"/"bob"
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  -- `inj39Bytes` (`pk39Bytes ++ [rngDhs]`) are disjoint from extra-leaf suffixes, anchor infixes, len 1, names
  (inj39Bytes.all fun b =>
    (extraLeaves.all fun e =>
      !(decide (e.2.2.length ≤ b.length) &&
        (b.drop (b.length - e.2.2.length) == e.2.2))) &&
    (anchor39Keys.all fun a => !isInfixBool a b) &&
    (b.length != 1) &&
    (shiftPqxdhSerNameBytes.all fun lb => b != lb))

private theorem cert_extra39_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      checkExtra39Bool (shiftExtraLeavesKg
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by
  rfl_kernel

private theorem cert_extra39 :
    checkExtra39Bool (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := cert_extra39_forced
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem cert_pk39_uniq :
    ((pk39Bytes.all fun p =>
       (p.length == 32) &&
       (p.any fun c => decide (128 ≤ c.toNat)) &&
       (concrete39Lit.all fun b => b != p)) &&
     ((List.range 6).all fun i =>
       (List.range 6).all fun j =>
         decide (i = j) || (pk39Bytes[i]! != pk39Bytes[j]!))) = true := by
  rfl_kernel

/-! ## 4. Structural `MemoDisj` Proof for `t9Clean 64` + `tMut3_23209` -/

private def AllAscii (b : HwBytes) : Prop := ∀ c ∈ b, c.toNat < 128

private def BytesDisj39 (b : HwBytes) : Prop :=
  (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ b) ∧ b ∉ pk39Bytes

private def MemoDisj39 (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g0 : Ghost) (t : DY.Bytes) : Prop :=
  ∀ y ∈ (gamma' interp' S0 g0 t).memo,
    (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2) ∧
    (y.2.2 ∉ pk39Bytes ∨
      ∃ s ∈ n39DhKeys, y.2.2 = gamma interp' S0 g0 (dhPk s) ∧
        y.2.1 = (gamma' interp' S0 g0 (dhPk s)).shape)

private theorem extraLeaves_len_nonAscii :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      (e.2.2.length = 32 ∨ e.2.2.length = 64) ∧ ∃ c ∈ e.2.2, 128 ≤ c.toNat := by
  have h := cert_extra39
  unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

private theorem pk39_props :
    (∀ p ∈ pk39Bytes, p.length = 32 ∧ (∃ c ∈ p, 128 ≤ c.toNat) ∧ ∀ b ∈ concrete39Lit, b ≠ p) ∧
    (∀ i < 6, ∀ j < 6, pk39Bytes[i]! = pk39Bytes[j]! → i = j) := by
  have h := cert_pk39_uniq
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  refine ⟨fun p hp => ?_, fun i hi j hj heq => ?_⟩
  · obtain ⟨⟨hl, ha⟩, hdisj⟩ := h.1 p hp
    exact ⟨hl, ha, hdisj⟩
  · rcases h.2 i hi j hj with rfl | hne
    · rfl
    · exact absurd heq hne

private theorem bytesDisj39_of_len_ne {b : HwBytes} (h32 : b.length ≠ 32) (h64 : b.length ≠ 64) :
    BytesDisj39 b := by
  refine ⟨fun e he heq => ?_, fun hpk => ?_⟩
  · rcases (extraLeaves_len_nonAscii e he).1 with h | h <;> rw [heq] at h <;> contradiction
  · exact h32 (pk39_props.1 b hpk).1

private theorem bytesDisj39_of_allAscii {b : HwBytes} (ha : AllAscii b) : BytesDisj39 b := by
  refine ⟨fun e he heq => ?_, fun hpk => ?_⟩
  · obtain ⟨c, hc, hge⟩ := (extraLeaves_len_nonAscii e he).2
    rw [heq] at hc; have hlt := ha c hc; omega
  · obtain ⟨c, hc, hge⟩ := (pk39_props.1 b hpk).2.1
    have hlt := ha c hc; omega

private theorem bytesDisj39_of_mem {b : HwBytes} (hm : b ∈ concrete39Lit) : BytesDisj39 b := by
  have h := cert_extra39
  unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  refine ⟨fun e he => h.1.1.1.1.2 e he b (List.mem_append_right _ hm), fun hpk => ?_⟩
  exact (pk39_props.1 b hpk).2.2 b hm rfl

private theorem pkExtraDisj39_of_mem {b : HwBytes} (hm : b ∈ pk39Bytes) :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ b := by
  have h := cert_extra39
  unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  intro e he
  exact h.1.1.1.1.2 e he b (List.mem_append_left _ hm)

private theorem allAscii_append {a b : HwBytes} (ha : AllAscii a) (hb : AllAscii b) :
    AllAscii (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact ha c h1
  · exact hb c h2

private theorem memoDisj39_lit {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (ba : ByteArray) (hb : BytesDisj39 (ofByteArray ba)) :
    MemoDisj39 interp' S0 g0 (DY.Literal.literalToBytes ba) := by
  intro y hy
  rw [gamma'_literalToBytes] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact ⟨hb.1, Or.inl hb.2⟩

private theorem memoDisj39_litOf {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (bs : HwBytes) (hb : BytesDisj39 bs) :
    MemoDisj39 interp' S0 g0 (litOf bs) := by
  intro y hy
  rw [gamma'_litOf] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact ⟨hb.1, Or.inl hb.2⟩

private theorem memoDisj39_rand {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {ts sz : Nat} (hsz : sz ≠ 0) (hb : BytesDisj39 (g0.σ ts sz)) :
    MemoDisj39 interp' S0 g0 (randTerm ts sz) := by
  intro y hy
  rw [gamma'_randTerm_nz interp' S0 g0 hsz] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact ⟨hb.1, Or.inl hb.2⟩

private theorem memoDisj39_concat {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {a b : DY.Bytes}
    (ha : MemoDisj39 interp' S0 g0 a) (hb : MemoDisj39 interp' S0 g0 b)
    (hroot : BytesDisj39 (gamma interp' S0 g0 a ++ gamma interp' S0 g0 b)) :
    MemoDisj39 interp' S0 g0 (DY.Concat.concat a b) := by
  intro y hy
  rw [gamma'_concat] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact ⟨hroot.1, Or.inl hroot.2⟩
  · exact ha y h1
  · exact hb y h2

private theorem memoDisj39_dhPk {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (hReal : RealPrimsMatch interp') {sk : DY.Bytes}
    (hsk_mem : sk ∈ n39DhKeys)
    (hlen : (gamma interp' S0 g0 sk).length = 32)
    (hsk : MemoDisj39 interp' S0 g0 sk)
    (hroot : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 g0 sk)) :
    MemoDisj39 interp' S0 g0 (dhPk sk) := by
  intro y hy
  have hg := gamma'_dhPk_real S0 g0 hReal hlen
  have hsh : (gamma' interp' S0 g0 (dhPk sk)).shape = dhPk (gamma' interp' S0 g0 sk).shape := by
    rw [hg]; rfl
  have hby : gamma interp' S0 g0 (dhPk sk) = x25519PubBytesFast (gamma interp' S0 g0 sk) :=
    gamma_dhPk_real S0 g0 hReal hlen
  rw [hg] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact ⟨hroot, Or.inr ⟨sk, hsk_mem, hby.symm, hsh.symm⟩⟩
  · exact hsk y h1

private theorem memoDisj39_agree_dhPk {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    {sk1 sk2 : DY.Bytes}
    (hs1 : sk1 ∈ n39DhKeys) (hs2 : sk2 ∈ n39DhKeys)
    (hl1 : (gamma interp' S0 g0 sk1).length = 32)
    (hl2 : (gamma interp' S0 g0 sk2).length = 32)
    (hsk1 : MemoDisj39 interp' S0 g0 sk1) (hsk2 : MemoDisj39 interp' S0 g0 sk2)
    (hpk1 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 g0 sk1))
    (hpk2 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 g0 sk2))
    (hroot : BytesDisj39 (x25519DhBytesFast (gamma interp' S0 g0 sk1)
      (x25519PubBytesFast (gamma interp' S0 g0 sk2)))) :
    MemoDisj39 interp' S0 g0 (DY.X25519.agree (dhPk sk2) sk1) := by
  have hdh_comm : x25519DhBytesFast (gamma interp' S0 g0 sk2)
        (x25519PubBytesFast (gamma interp' S0 g0 sk1)) =
      x25519DhBytesFast (gamma interp' S0 g0 sk1)
        (x25519PubBytesFast (gamma interp' S0 g0 sk2)) := by
    have hcomm := hc.1.x25519_agreement_commutes
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp' S0 g0 sk2))
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp' S0 g0 sk1))
    rw [← Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Dh_real hReal hl2
          (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _),
        ← Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hReal hl1,
        hcomm,
        Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hReal hl2,
        Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Dh_real hReal hl1
          (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _)]
  have hpk1_len : (gamma interp' S0 g0 (dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S0 g0 hReal hl1]
    exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _
  have hpk2_len : (gamma interp' S0 g0 (dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S0 g0 hReal hl2]
    exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _
  have hm_pk1 := memoDisj39_dhPk hReal hs1 hl1 hsk1 hpk1
  have hm_pk2 := memoDisj39_dhPk hReal hs2 hl2 hsk2 hpk2
  intro y hy
  unfold DY.X25519.agree at hy
  rw [x25519Key_dhPk_eq sk2] at hy
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes] at hy
  have hv : (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ := DY.BytesView.view_pack _
  rw [hv] at hy; dsimp only at hy
  split at hy
  · change y ∈ (gamma' interp' S0 g0
      ({ pk := dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_dh_pack_real S0 g0 hReal hpk2_len hl1] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · dsimp only
      change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519DhBytesFast (gamma interp' S0 g0 sk1) (gamma interp' S0 g0 (dhPk sk2))) ∧
        (x25519DhBytesFast (gamma interp' S0 g0 sk1) (gamma interp' S0 g0 (dhPk sk2)) ∉ pk39Bytes ∨ _)
      rw [gamma_dhPk_real S0 g0 hReal hl2]; exact ⟨hroot.1, Or.inl hroot.2⟩
    · exact hm_pk2 y h1
    · exact hsk1 y h2
  · change y ∈ (gamma' interp' S0 g0
      ({ pk := dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_dh_pack_real S0 g0 hReal hpk1_len hl2] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · dsimp only
      change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519DhBytesFast (gamma interp' S0 g0 sk2) (gamma interp' S0 g0 (dhPk sk1))) ∧
        (x25519DhBytesFast (gamma interp' S0 g0 sk2) (gamma interp' S0 g0 (dhPk sk1)) ∉ pk39Bytes ∨ _)
      rw [gamma_dhPk_real S0 g0 hReal hl1, hdh_comm]; exact ⟨hroot.1, Or.inl hroot.2⟩
    · exact hm_pk1 y h1
    · exact hsk2 y h2

private theorem memoDisj39_kdf {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (hReal : RealPrimsMatch interp') {salt ikm : DY.Bytes}
    (hs : MemoDisj39 interp' S0 g0 salt) (hi : MemoDisj39 interp' S0 g0 ikm)
    (hroot : BytesDisj39 (hmacSha256Fast (gamma interp' S0 g0 salt) (gamma interp' S0 g0 ikm))) :
    MemoDisj39 interp' S0 g0 (DY.KdfExtract.kdfExtract salt ikm) := by
  intro y hy
  rw [gamma'_kdfExtract_real S0 g0 hReal] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact ⟨hroot.1, Or.inl hroot.2⟩
  · exact hs y h1
  · exact hi y h2

private theorem memoDisj39_kemPk {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {sk : DY.Bytes} (hsk : MemoDisj39 interp' S0 g0 sk) :
    MemoDisj39 interp' S0 g0 (DY.PQKem.kemPk sk) := by
  intro y hy
  rw [gamma'_kemPk] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hsk y hy

private theorem memoDisj39_spqrInit {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {a p : DY.Bytes}
    (ha : MemoDisj39 interp' S0 g0 a) (hp : MemoDisj39 interp' S0 g0 p) :
    MemoDisj39 interp' S0 g0 (DY.Spqr.spqrInit a p) := by
  intro y hy
  unfold DY.Spqr.spqrInit gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S0)
        (concretizeAll interp' S0 g0)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact ha y h1
  · exact hp y h2

private theorem memoDisj39_spqrChainKey {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {a p i : DY.Bytes}
    (ha : MemoDisj39 interp' S0 g0 a) (hp : MemoDisj39 interp' S0 g0 p)
    (hi : MemoDisj39 interp' S0 g0 i) :
    MemoDisj39 interp' S0 g0 (DY.Spqr.spqrChainKey a p i) := by
  intro y hy
  unfold DY.Spqr.spqrChainKey gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S0)
        (concretizeAll interp' S0 g0)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2 | h3
  · exact ha y h1
  · exact hp y h2
  · exact hi y h3

private theorem memoDisj39_spqrSendState {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {st c : DY.Bytes}
    (hs : MemoDisj39 interp' S0 g0 st) (hc : MemoDisj39 interp' S0 g0 c) :
    MemoDisj39 interp' S0 g0 (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S0)
        (concretizeAll interp' S0 g0)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hc y h2

private theorem memoDisj39_spqrSendMsg {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {st c : DY.Bytes}
    (hs : MemoDisj39 interp' S0 g0 st) (hc : MemoDisj39 interp' S0 g0 c) :
    MemoDisj39 interp' S0 g0 (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S0)
        (concretizeAll interp' S0 g0)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hc y h2

private theorem memoDisj39_spqrRecvState {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {st m : DY.Bytes}
    (hs : MemoDisj39 interp' S0 g0 st) (hm : MemoDisj39 interp' S0 g0 m) :
    MemoDisj39 interp' S0 g0 (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S0)
        (concretizeAll interp' S0 g0)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hm y h2

private theorem memoDisj39_trunc8 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {x : DY.Bytes} (hx : MemoDisj39 interp' S0 g0 x) :
    MemoDisj39 interp' S0 g0 (DY.Trunc.trunc8 x) := by
  intro y hy
  rw [gamma'_trunc8] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · have hb := bytesDisj39_of_len_ne (b := (gamma' interp' S0 g0 x).bytes.take 8)
      (by simp [List.length_take]; omega) (by simp [List.length_take]; omega)
    exact ⟨hb.1, Or.inl hb.2⟩
  · exact hx y h1

private theorem memoDisj39_trWireMsg {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation)
    (hrk : MemoDisj39 interp' S0 g0 rk) (hct : MemoDisj39 interp' S0 g0 ct)
    (hpq : MemoDisj39 interp' S0 g0 pq)
    (hroot : BytesDisj39 (gamma interp' S0 g0 (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev))) :
    MemoDisj39 interp' S0 g0 (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := by
  intro y hy
  have h1 := gamma'_trWireMsg interp' S0 g0 ver rk cnt pcnt ct pq ev
  have hbytes : (gamma' interp' S0 g0 (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev)).bytes =
      gamma interp' S0 g0 (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := rfl
  rw [h1] at hy hbytes
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hbytes
  rcases hy with rfl | h1' | h2' | h3'
  · have hb := hbytes ▸ hroot; exact ⟨hb.1, Or.inl hb.2⟩
  · exact hrk y h1'
  · exact hct y h2'
  · exact hpq y h3'

private theorem memoDisj39_symEnc {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (hReal : RealPrimsMatch interp') {k iv pt : DY.Bytes}
    (hk32 : (gamma interp' S0 g0 k).length = 32)
    (hiv16 : 16 ≤ (gamma interp' S0 g0 iv).length)
    (hk : MemoDisj39 interp' S0 g0 k) (hiv : MemoDisj39 interp' S0 g0 iv)
    (hpt : MemoDisj39 interp' S0 g0 pt)
    (hroot : BytesDisj39 (aesCbcEncryptFast (gamma interp' S0 g0 k) (gamma interp' S0 g0 iv)
      (gamma interp' S0 g0 pt))) :
    MemoDisj39 interp' S0 g0 (DY.SymEnc.symEnc k iv pt) := by
  intro y hy
  rw [gamma'_symEnc_real S0 g0 hReal hk32 hiv16] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2 | h3
  · exact ⟨hroot.1, Or.inl hroot.2⟩
  · exact hk y h1
  · exact hiv y h2
  · exact hpt y h3

private theorem memoDisj39_bool_mem {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    MemoDisj39 interp' S0 g0 p ∧ (gamma interp' S0 g0 p).length = 1 := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 1 := by unfold ofByteArray; simp [hsz]
  refine ⟨memoDisj39_lit ba (bytesDisj39_of_len_ne (by omega) (by omega)), ?_⟩
  rw [gamma_literalToBytes_eq]; exact hlen

private theorem memoDisj39_slowNat_mem {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} : ∀ (n : Nat) {p : DY.Bytes},
    p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
    MemoDisj39 interp' S0 g0 p ∧ (gamma interp' S0 g0 p).length = 1
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact memoDisj39_bool_mem false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact memoDisj39_bool_mem true h1
    · exact memoDisj39_slowNat_mem n h2

private theorem slowNat_serialize_len {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} : ∀ (n : Nat),
    (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).map
      fun p => (gamma interp' S0 g0 p).length).sum = n + 1
  | 0 => by
    rw [slowNat_serialize_zero]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton false
    rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
  | n + 1 => by
    rw [slowNat_serialize_succ, List.map_append, List.sum_append]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton true
    rw [hser, slowNat_serialize_len n]
    simp [gamma_literalToBytes_eq, ofByteArray, hsz]; omega

private theorem memoDisj39_uint32_mem {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    MemoDisj39 interp' S0 g0 p ∧ (gamma interp' S0 g0 p).length = 4 := by
  obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 4 := by unfold ofByteArray; simp [hsz]
  refine ⟨memoDisj39_lit ba (bytesDisj39_of_len_ne (by omega) (by omega)), ?_⟩
  rw [gamma_literalToBytes_eq]; exact hlen

private theorem memoDisj39_slowString_ascii {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} (s : String)
    (hs : AllAscii (shiftUtf8HwBytes s)) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    MemoDisj39 interp' S0 g0 p := by
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact (memoDisj39_slowNat_mem _ hnat).1
  · exact memoDisj39_lit _ (bytesDisj39_of_allAscii (by rw [ofByteArray_toUTF8_eq_shift]; exact hs))

private theorem memoDisj39_concatPrefixes_short {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, MemoDisj39 interp' S0 g0 p) →
      MemoDisj39 interp' S0 g0 tail →
      (ps.map fun p => (gamma interp' S0 g0 p).length).sum + (gamma interp' S0 g0 tail).length < 32 →
      MemoDisj39 interp' S0 g0 (_root_.Comparse.concatPrefixes ps tail) ∧
      (gamma interp' S0 g0 (_root_.Comparse.concatPrefixes ps tail)).length =
        (ps.map fun p => (gamma interp' S0 g0 p).length).sum + (gamma interp' S0 g0 tail).length
  | [], tail, _, ht, _ => by rw [concatPrefixes_nil]; simp [ht]
  | p :: ps, tail, hps, ht, hlt => by
    rw [concatPrefixes_cons]
    simp only [List.map_cons, List.sum_cons] at hlt ⊢
    have hrest := memoDisj39_concatPrefixes_short
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht (by omega)
    have hlen : (gamma interp' S0 g0 p ++
        gamma interp' S0 g0 (_root_.Comparse.concatPrefixes ps tail)).length =
        (gamma interp' S0 g0 p).length +
        ((ps.map fun q => (gamma interp' S0 g0 q).length).sum + (gamma interp' S0 g0 tail).length) := by
      rw [List.length_append, hrest.2]
    refine ⟨memoDisj39_concat (hps p List.mem_cons_self) hrest.1
        (bytesDisj39_of_len_ne (by omega) (by omega)), ?_⟩
    rw [gamma_concat, hlen]; omega

private theorem memoDisj39_recvTailTerm {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} (c : RecvChain) (hc : c.rIdx < 20) :
    MemoDisj39 interp' S0 g0 (recvTailTerm c) := by
  unfold recvTailTerm
  have hemp_l : (gamma interp' S0 g0 Comparse.BytesLike.empty).length = 0 := by
    change (gamma interp' S0 g0 (DY.Literal.literalToBytes .empty)).length = 0
    rw [gamma_literalToBytes_eq]; rfl
  have hemp_m : MemoDisj39 interp' S0 g0 Comparse.BytesLike.empty :=
    memoDisj39_lit .empty (bytesDisj39_of_len_ne (by simp [ofByteArray]) (by simp [ofByteArray]))
  have hu_sum : (((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize
      c.index).map fun p => (gamma interp' S0 g0 p).length).sum = 4 := by
    obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton c.index
    rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
  refine (memoDisj39_concatPrefixes_short (fun p hp => ?_) hemp_m ?_).1
  · rcases List.mem_append.mp hp with h1 | h2
    · exact (memoDisj39_uint32_mem c.index h1).1
    · exact (memoDisj39_slowNat_mem c.rIdx h2).1
  · rw [List.map_append, List.sum_append, hu_sum, slowNat_serialize_len c.rIdx, hemp_l]
    omega

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem cert_allAscii_utf8_const :
    (((shiftUtf8HwBytes "alice").all fun c => decide (c.toNat < 128)) &&
    ((shiftUtf8HwBytes "bob").all fun c => decide (c.toNat < 128)) &&
    (pqxdhLabelBytes.all fun c => decide (c.toNat < 128)) &&
    (whisperRatchetBytes.all fun c => decide (c.toNat < 128)) &&
    (localWhisperMessageKeysBytes.all fun c => decide (c.toNat < 128)) &&
    (zeroSaltBytes.all fun c => decide (c.toNat < 128)) &&
    (spqrA2BBytes.all fun c => decide (c.toNat < 128)) &&
    (spqrB2ABytes.all fun c => decide (c.toNat < 128)) &&
    (spqrIdx1Bytes.all fun c => decide (c.toNat < 128))) = true := by
  rfl_kernel

private theorem allAscii_utf8_const :
    AllAscii (shiftUtf8HwBytes "alice") ∧
    AllAscii (shiftUtf8HwBytes "bob") ∧
    AllAscii pqxdhLabelBytes ∧
    AllAscii whisperRatchetBytes ∧
    AllAscii localWhisperMessageKeysBytes ∧
    AllAscii zeroSaltBytes ∧
    AllAscii spqrA2BBytes ∧
    AllAscii spqrB2ABytes ∧
    AllAscii spqrIdx1Bytes := by
  have hb := cert_allAscii_utf8_const
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1.1.1.1.1.1.1, hb.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.2, hb.1.1.1.1.1.2,
    hb.1.1.1.1.2, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩

private theorem cert_lit_lens_39 :
    ((lit_ikAPk.length == 32) && (lit_ikBPk.length == 32) && (lit_spkBPk.length == 32) &&
    (lit_ekPk.length == 32) && (lit_dhsAPk.length == 32) && (lit_dhsBPk.length == 32) &&
    (lit_dh1.length == 32) && (lit_dh2.length == 32) && (lit_dh3.length == 32) &&
    (lit_dhInit.length == 32) && (lit_dhBob.length == 32) &&
    (lit_pqPrk.length == 32) && (lit_keysRk.length == 32) && (lit_keysCk.length == 32) &&
    (lit_keysPqr.length == 32) && (lit_stA0Prk.length == 32) && (lit_stA0Rk.length == 32) &&
    (lit_stA0Cks.length == 32) && (lit_salt1.length == 32) && (lit_seed1.length == 32) &&
    (lit_stA1Cks.length == 32) && (lit_tg40_prk.length == 32) && (lit_tg40_ck.length == 32) &&
    (lit_tg40_mk.length == 32) && (lit_tg40_iv.length == 32) && (lit_tg40_fmac.length == 32) &&
    (lit_wire1.length == 135) && (ct0_23209.length == 16) && (mac1_23209.length == 8) &&
    (compKyberCt0.length == 1568) && (compKyberSs0.length == 32) &&
    (discontinuityBytes.length == 32) && (pqxdhLabelBytes.length == 46) &&
    (whisperRatchetBytes.length == 14) && (localWhisperMessageKeysBytes.length == 18) &&
    (c1PtFast.length == 9) && (body3Fast_n39.length == 105) && (wire3Fast_n39.length == 97) &&
    (mac3Fast_n39.length == 8) && (ct3Fast_n39.length == 16) && (pq3Fast_n39.length == 37) &&
    (dhsBFast_23209.length == 32) && (lit_rkB1.length == 32)) = true := by
  rfl_kernel

private theorem eq_wire3Fast_n39 :
    DY.Libsignal.Composed.Refinement.trWireBytes [] DY.TrWire.canonicalVariation
      { version := 0, ratchetKey := lit_dhsAPk, counter := 1, previousCounter := 0,
        ciphertext := ct3Fast_n39 } pq3Fast_n39 = wire3Fast_n39 :=
  eq_of_beq (by rfl_kernel)

private theorem eq_body3Fast_n39 : wire3Fast_n39 ++ mac3Fast_n39 = body3Fast_n39 :=
  eq_of_beq (by rfl_kernel)

private theorem assumedInjective_concat (a b : DY.Bytes) :
    assumedInjective (DY.Concat.concat a b) = false := by
  change assumedInjective ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack = false
  unfold assumedInjective
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none,
    Option.isSome_none, Bool.or_false]

private theorem assumedInjective_trWireMsg (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    assumedInjective (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) = false := by
  change assumedInjective
    ({ version := ver, senderRatchetKey := rk, counter := cnt, previousCounter := pcnt,
       ciphertext := ct, pqRatchet := pq, encodingVariation := ev } :
      DY.TrWire.TrWireMsg.SubF DY.Bytes).pack = false
  unfold assumedInjective
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none,
    Option.isSome_none, Bool.or_false]

private theorem assumedInjective_litOf (bs : HwBytes) :
    assumedInjective (litOf bs) = false := by
  change assumedInjective ({ lit := ByteArray.mk (bs.map UInt8.ofBitVec).toArray } :
      DY.Literal.Literal.SubF DY.Bytes).pack = false
  unfold assumedInjective
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none,
    Option.isSome_none, Bool.or_false]

private theorem serialize_pqxdh_memo_n39 (interp' : ExternInterpretation)
    (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsk_m : MemoDisj39 interp' S0 g0 ls.state.sk)
    (hsk_anc : gamma interp' S0 g0 ls.state.sk ∈ anchor39Keys) :
    MemoDisj39 interp' S0 g0 (DY.Comparse.serialize ls) := by
  have hcert := cert_extra39
  unfold checkExtra39Bool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  have hno_inf : ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      ¬ List.IsInfix (gamma interp' S0 g0 ls.state.sk) e.2.2 := fun e he =>
    not_isInfix_of_bool (eq_false_of_not_eq_true (hcert.1.1.1.2 e he _ hsk_anc))
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      MemoDisj39 interp' S0 g0 p := by
    intro p hp
    simp only [List.mem_append] at hp
    rcases hp with h1 | h2 | h3
    · rcases hpart with hp' | hp' <;> rw [hp'] at h1
      · exact memoDisj39_slowString_ascii "alice" allAscii_utf8_const.1 h1
      · exact memoDisj39_slowString_ascii "bob" allAscii_utf8_const.2.1 h1
    · exact (memoDisj39_bool_mem _ h2).1
    · exact (memoDisj39_bool_mem _ h3).1
  have hcp : ∀ (ps : List DY.Bytes), (∀ p ∈ ps, MemoDisj39 interp' S0 g0 p) →
      MemoDisj39 interp' S0 g0 (_root_.Comparse.concatPrefixes ps ls.state.sk) ∧
      List.IsSuffix (gamma interp' S0 g0 ls.state.sk)
        (gamma interp' S0 g0 (_root_.Comparse.concatPrefixes ps ls.state.sk)) := by
    intro ps
    induction ps with
    | nil =>
      intro _; rw [concatPrefixes_nil]; exact ⟨hsk_m, List.suffix_rfl⟩
    | cons p rest ih =>
      intro hmem
      rw [concatPrefixes_cons]
      have ⟨hmr, hsuf⟩ := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      have hsuf' : List.IsSuffix (gamma interp' S0 g0 ls.state.sk)
          (gamma interp' S0 g0 p ++ gamma interp' S0 g0 (_root_.Comparse.concatPrefixes rest ls.state.sk)) := by
        obtain ⟨pre, hpre⟩ := hsuf
        exact ⟨gamma interp' S0 g0 p ++ pre, by rw [List.append_assoc, hpre]⟩
      refine ⟨memoDisj39_concat (hmem p List.mem_cons_self) hmr ?_, ?_⟩
      · refine ⟨fun e he heq => hno_inf e he (by rw [heq]; exact hsuf'.isInfix), fun hpk => ?_⟩
        have hni_pk := not_isInfix_of_bool (eq_false_of_not_eq_true
          ((hcert.2 _ (List.mem_append_left _ hpk)).1.1.2 _ hsk_anc))
        exact hni_pk hsuf'.isInfix
      · rw [gamma_concat]; exact hsuf'
  rw [serialize_local_pqxdh_eq_bridge]
  exact (hcp _ hps).1

/-! ## 5. Main `ExtraLeavesDisjoint` & `DhKeysDisjoint` for `t9Clean 64` + `tMut3_23209` -/

theorem extraAndDhDisjoint_n39_clean5
    {interp : ExternInterpretation}
    (_hc : ExternContractsHoldKeygen interp) (hReal : RealPrimsMatch (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hc0 : ExternContractsHoldCli (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hSpqr : RealSpqrSemantics (bridgeSem interp keygenSetup))
    (hkpk : (bridgeSem interp keygenSetup).kemPk (fillFresh 16 64) = compKyberPk)
    (ha : (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).alice = "alice")
    (hb : (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).bob = "bob")
    (hopk : (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).withOpk = false) :
    let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
    let r0 := compRecordsReal interp' setup
    let S0 := bridgeSem interp keygenSetup
    ExtraLeavesDisjoint interp' r0 S0 gClean23209 (t9Clean 64) (visClean5 64)
      [tMut3_23209] (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r0 S0 gClean23209 (t9Clean 64) (visClean5 64)
      [tMut3_23209] (shiftExtraLeavesKg keygenSetup false) n39DhKeys := by
  set interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  set r0 := compRecordsReal interp' setup
  set S0 := bridgeSem interp keygenSetup
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, hl23⟩, hl24⟩, hl32⟩, hl38⟩
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, hr38⟩ :=
    gamma_gClean23209_rands interp' S0
  obtain ⟨hpk0, hpk5, hpk10, hpk22, hpk24, hpk38⟩ := gamma_gClean23209_pks S0 hReal
  obtain ⟨hct0, hrk0, hck0, hpqr0⟩ := gamma_gClean23209_o1 hc0 hReal hkpk
  obtain ⟨hkey0, hinitA, hpqMsg1, hspqr1, hstA0_rk, hstA0_cks, hstA1_cks,
    hct1, hwire1, hmac1, henc1⟩ := gamma_gClean23209_enc1 hc0 hReal hSpqr hkpk
  have hLb := cert_lit_lens_39
  simp only [Bool.and_eq_true, beq_iff_eq] at hLb
  rcases hLb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl_ikAPk, hl_ikBPk⟩, hl_spkBPk⟩, hl_ekPk⟩,
    hl_dhsAPk⟩, hl_dhsBPk⟩, hl_dh1⟩, hl_dh2⟩, hl_dh3⟩, hl_dhInit⟩, hl_dhBob⟩,
    hl_pqPrk⟩, hl_keysRk⟩, hl_keysCk⟩, hl_keysPqr⟩, hl_stA0Prk⟩, hl_stA0Rk⟩,
    hl_stA0Cks⟩, hl_salt1⟩, hl_seed1⟩, hl_stA1Cks⟩, hl_tg40_prk⟩, hl_tg40_ck⟩,
    hl_tg40_mk⟩, hl_tg40_iv⟩, hl_tg40_fmac⟩, hl_wire1⟩, hl_ct0⟩, hl_mac1⟩,
    hl_kyberCt0⟩, hl_kyberSs0⟩, hl_disc⟩, hl_pqLbl⟩, hl_wrLbl⟩, hl_wmkLbl⟩,
    hl_c1Pt⟩, hl_body3⟩, hl_wire3⟩, hl_mac3⟩, hl_ct3⟩, hl_pq3⟩, hl_dhsB⟩, hl_rkB1⟩
  have hA := allAscii_utf8_const
  have hlb1 : gamma interp' S0 gClean23209 (litByte 1) = [0x01#8] := gamma_litByte_eq interp' S0 gClean23209 1
  have hlb2 : gamma interp' S0 gClean23209 (litByte 2) = [0x02#8] := gamma_litByte_eq interp' S0 gClean23209 2
  have hlb3 : gamma interp' S0 gClean23209 (litByte 3) = [0x03#8] := gamma_litByte_eq interp' S0 gClean23209 3
  have hlb5 : gamma interp' S0 gClean23209 (litByte 5) = [0x05#8] := gamma_litByte_eq interp' S0 gClean23209 5
  -- Leaf `MemoDisj39` facts
  have m0 : MemoDisj39 interp' S0 gClean23209 (tRnd 0 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 hbSetup.aliceId; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m5 : MemoDisj39 interp' S0 gClean23209 (tRnd 5 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 hbSetup.bobId; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m10 : MemoDisj39 interp' S0 gClean23209 (tRnd 10 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 hbSetup.spk; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m16 : MemoDisj39 interp' S0 gClean23209 (tRnd 16 64) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 (fillFresh 16 64); exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m22 : MemoDisj39 interp' S0 gClean23209 (tRnd 22 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 rngEkFast; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m23 : MemoDisj39 interp' S0 gClean23209 (tRnd 23 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 compKyberE0; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m24 : MemoDisj39 interp' S0 gClean23209 (tRnd 24 32) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 rngDhsFast; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m31 : MemoDisj39 interp' S0 gClean23209 (tRnd 31 32) :=
    memoDisj39_rand (by decide)
      (bytesDisj39_of_len_ne (by change c1PtFast.length ≠ 32; omega)
        (by change c1PtFast.length ≠ 64; omega))
  have m32 : MemoDisj39 interp' S0 gClean23209 (tRnd 32 64) :=
    memoDisj39_rand (by decide) (by change BytesDisj39 mlkemSeed0; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have m38 : MemoDisj39 interp' S0 gClean23209 (tRnd 38 32) :=
    memoDisj39_rand (by decide)
      (by change BytesDisj39 Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.rngMsg39
          rw [rngMsg39_eq_dhsBFast]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have h38_fast : gamma interp' S0 gClean23209 (tRnd 38 32) = dhsBFast_23209 :=
    hr38.trans rngMsg39_eq_dhsBFast
  -- Public keys `MemoDisj39`
  have dPk0 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 0 32)) := by
    rw [hr0]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ikAPub_23209; rw [eq_ikAPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have dPk5 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 5 32)) := by
    rw [hr5]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ikBPub_23209; rw [eq_ikBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have dPk10 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 10 32)) := by
    rw [hr10]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ spkBPub_23209; rw [eq_spkBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have dPk22 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 22 32)) := by
    rw [hr22]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ekAPub_23209; rw [eq_ekPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have dPk24 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 24 32)) := by
    rw [hr24]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ dhsAPub_23209; rw [eq_dhsAPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have dPk38 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 38 32)) := by
    rw [h38_fast, eq_dhsBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes])
  have mPk0 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 0 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr0.symm ▸ hl0) m0 dPk0
  have mPk5 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 5 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr5.symm ▸ hl5) m5 dPk5
  have mPk10 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 10 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr10.symm ▸ hl10) m10 dPk10
  have mPk22 : MemoDisj39 interp' S0 gClean23209 o1Pure.ek :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr22.symm ▸ hl22) m22 dPk22
  have mPk24 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 24 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr24.symm ▸ hl24) m24 dPk24
  -- KEM encap (`o1Pure.ct`) and KEM SS
  have hpk16 : gamma interp' S0 gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) = compKyberPk := by
    unfold gamma; rw [gamma'_kemPk]; change S0.kemPk (gamma interp' S0 gClean23209 (tRnd 16 64)) = _
    rw [hr16, hkpk]
  have mKemPk : MemoDisj39 interp' S0 gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) :=
    memoDisj39_kemPk m16
  have hpk16_len : (gamma interp' S0 gClean23209 (DY.PQKem.kemPk (tRnd 16 64))).length = 1568 := by
    rw [hpk16]; exact Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length
  have mCt0 : MemoDisj39 interp' S0 gClean23209 o1Pure.ct := by
    intro y hy
    have he32 : (gamma interp' S0 gClean23209 (tRnd 23 32)).length = 32 := hr23.symm ▸ hl23
    have hbytes : (gamma' interp' S0 gClean23209
        ({ pk := DY.PQKem.kemPk (tRnd 16 64), entropy := tRnd 23 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack).bytes =
        compKyberCt0 := hct0
    change y ∈ (gamma' interp' S0 gClean23209
        ({ pk := DY.PQKem.kemPk (tRnd 16 64), entropy := tRnd 23 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
    unfold gamma' at hy hbytes
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp')
          (concretizeAll interp' S0 gClean23209)] at hy hbytes
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap] at hy hbytes
    have he32' : ((tRnd 23 32).rec (concretizeAll interp' S0 gClean23209)).bytes.length = 32 := he32
    simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy hbytes
    rcases hy with hy0 | h1 | h2
    · rw [hy0]
      have hb' : BytesDisj39 compKyberCt0 := bytesDisj39_of_len_ne (by omega) (by omega)
      change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ _) ∧ _
      rw [hbytes]; exact ⟨hb'.1, Or.inl hb'.2⟩
    · exact mKemPk y h1
    · exact m23 y h2
  have hss0_g : gamma interp' S0 gClean23209
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 = compKyberSs0 :=
    Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real.gamma_kemEncap_snd_row0
      S0 gClean23209 hReal hpk16 hr23
  have mSs0 : MemoDisj39 interp' S0 gClean23209
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
    intro y hy
    have he32 : (gamma interp' S0 gClean23209 (tRnd 23 32)).length = 32 := hr23.symm ▸ hl23
    have hbytes : (gamma' interp' S0 gClean23209
        ({ pk := DY.PQKem.kemPk (tRnd 16 64), entropy := tRnd 23 32 } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).bytes =
        compKyberSs0 := hss0_g
    change y ∈ (gamma' interp' S0 gClean23209
        ({ pk := DY.PQKem.kemPk (tRnd 16 64), entropy := tRnd 23 32 } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
    unfold gamma' at hy hbytes
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp' S0)
          (concretizeAll interp' S0 gClean23209)] at hy hbytes
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS] at hy hbytes
    have he32' : ((tRnd 23 32).rec (concretizeAll interp' S0 gClean23209)).bytes.length = 32 := he32
    simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy hbytes
    rcases hy with hy0 | h1 | h2
    · rw [hy0]
      have hb' : BytesDisj39 compKyberSs0 := bytesDisj39_of_mem (by simp [concrete39Lit])
      change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ _) ∧ _
      rw [hbytes]; exact ⟨hb'.1, Or.inl hb'.2⟩
    · exact mKemPk y h1
    · exact m23 y h2
  -- DH terms
  have hdh1_g : gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32)) = lit_dh1 := by
    rw [gamma_agree_dhPk_real S0 gClean23209 hc0 hReal (hr0.symm ▸ hl0) (hr10.symm ▸ hl10), hr0, hr10]
    change x25519DhBytesFast hbSetup.aliceId spkBPub_23209 = lit_dh1; rw [eq_spkBPk, eq_dh1]
  have hdh2_g : gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32)) = lit_dh2 := by
    rw [gamma_agree_dhPk_real S0 gClean23209 hc0 hReal (hr22.symm ▸ hl22) (hr5.symm ▸ hl5), hr22, hr5]
    change x25519DhBytesFast rngEkFast ikBPub_23209 = lit_dh2; rw [eq_ikBPk, eq_dh2]
  have hdh3_g : gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) = lit_dh3 := by
    rw [gamma_agree_dhPk_real S0 gClean23209 hc0 hReal (hr22.symm ▸ hl22) (hr10.symm ▸ hl10), hr22, hr10]
    change x25519DhBytesFast rngEkFast spkBPub_23209 = lit_dh3; rw [eq_spkBPk, eq_dh3]
  have hdhInit_g : gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)) = lit_dhInit := by
    rw [gamma_agree_dhPk_real S0 gClean23209 hc0 hReal (hr24.symm ▸ hl24) (hr10.symm ▸ hl10), hr24, hr10]
    change x25519DhBytesFast rngDhsFast spkBPub_23209 = lit_dhInit; rw [eq_spkBPk, eq_dhInit]
  have hdhBob_g : gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)) = lit_dhBob := by
    rw [gamma_agree_dhPk_real S0 gClean23209 hc0 hReal (hr38.symm ▸ hl38) (hr24.symm ▸ hl24), h38_fast, hr24]
    change x25519DhBytesFast dhsBFast_23209 dhsAPub_23209 = lit_dhBob; rw [eq_dhsAPk, eq_dhBob]
  have mDh1 := memoDisj39_agree_dhPk hc0 hReal (by simp [n39DhKeys]) (by simp [n39DhKeys])
    (hr0.symm ▸ hl0) (hr10.symm ▸ hl10) m0 m10 dPk0 dPk10
    (by rw [hr0, hr10]; change BytesDisj39 (x25519DhBytesFast hbSetup.aliceId spkBPub_23209)
        rw [eq_spkBPk, eq_dh1]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have mDh2 := memoDisj39_agree_dhPk hc0 hReal (by simp [n39DhKeys]) (by simp [n39DhKeys])
    (hr22.symm ▸ hl22) (hr5.symm ▸ hl5) m22 m5 dPk22 dPk5
    (by rw [hr22, hr5]; change BytesDisj39 (x25519DhBytesFast rngEkFast ikBPub_23209)
        rw [eq_ikBPk, eq_dh2]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have mDh3 := memoDisj39_agree_dhPk hc0 hReal (by simp [n39DhKeys]) (by simp [n39DhKeys])
    (hr22.symm ▸ hl22) (hr10.symm ▸ hl10) m22 m10 dPk22 dPk10
    (by rw [hr22, hr10]; change BytesDisj39 (x25519DhBytesFast rngEkFast spkBPub_23209)
        rw [eq_spkBPk, eq_dh3]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have mDhInit := memoDisj39_agree_dhPk hc0 hReal (by simp [n39DhKeys]) (by simp [n39DhKeys])
    (hr24.symm ▸ hl24) (hr10.symm ▸ hl10) m24 m10 dPk24 dPk10
    (by rw [hr24, hr10]; change BytesDisj39 (x25519DhBytesFast rngDhsFast spkBPub_23209)
        rw [eq_spkBPk, eq_dhInit]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have mDhBob := memoDisj39_agree_dhPk hc0 hReal (by simp [n39DhKeys]) (by simp [n39DhKeys])
    (hr38.symm ▸ hl38) (hr24.symm ▸ hl24) m38 m24 dPk38 dPk24
    (by rw [h38_fast, hr24]; change BytesDisj39 (x25519DhBytesFast dhsBFast_23209 dhsAPub_23209)
        rw [eq_dhsAPk, eq_dhBob]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  -- Literals helper
  have mLitByte : ∀ b : UInt8, MemoDisj39 interp' S0 gClean23209 (litByte b) := fun b =>
    memoDisj39_lit _ (bytesDisj39_of_len_ne (by simp [ofByteArray]) (by simp [ofByteArray]))
  have hLitStr_g : ∀ s, gamma interp' S0 gClean23209 (lit s) = shiftUtf8HwBytes s := fun s => by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]
  have mLitStr : ∀ s, AllAscii (shiftUtf8HwBytes s) → MemoDisj39 interp' S0 gClean23209 (lit s) :=
    fun s hs => memoDisj39_lit _ (bytesDisj39_of_allAscii (by rw [ofByteArray_toUTF8_eq_shift]; exact hs))
  have mZero : MemoDisj39 interp' S0 gClean23209 zeroSalt :=
    memoDisj39_lit _ (bytesDisj39_of_allAscii hA.2.2.2.2.2.1)
  have mDisc : MemoDisj39 interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity :=
    memoDisj39_lit _ (by change BytesDisj39 discontinuityBytes; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  -- PQXDH IKM & KDF (`o1Pure.keys.{rk, ck, pqr}`)
  have mIkm3 := memoDisj39_concat mDh3 mSs0
    (by rw [hdh3_g, hss0_g]; exact bytesDisj39_of_mem (by simp [concrete39Lit]))
  have mIkm2 := memoDisj39_concat mDh2 mIkm3
    (bytesDisj39_of_len_ne
      (by rw [hdh2_g, gamma_concat, hdh3_g, hss0_g]; simp only [List.length_append]; omega)
      (by rw [hdh2_g, gamma_concat, hdh3_g, hss0_g]; simp only [List.length_append]; omega))
  have mIkm1 := memoDisj39_concat mDh1 mIkm2
    (bytesDisj39_of_len_ne
      (by rw [hdh1_g, gamma_concat, gamma_concat, hdh2_g, hdh3_g, hss0_g]; simp only [List.length_append]; omega)
      (by rw [hdh1_g, gamma_concat, gamma_concat, hdh2_g, hdh3_g, hss0_g]; simp only [List.length_append]; omega))
  have mIkm := memoDisj39_concat mDisc mIkm1
    (bytesDisj39_of_len_ne
      (by rw [show gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes from gamma_literalToBytes_eq _ _ _ _,
              gamma_concat, gamma_concat, gamma_concat, hdh1_g, hdh2_g, hdh3_g, hss0_g]
          simp only [List.length_append]; omega)
      (by rw [show gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes from gamma_literalToBytes_eq _ _ _ _,
              gamma_concat, gamma_concat, gamma_concat, hdh1_g, hdh2_g, hdh3_g, hss0_g]
          simp only [List.length_append]; omega))
  have hpqPrk_g : gamma interp' S0 gClean23209
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2)) = lit_pqPrk := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    rw [gamma_hmac_real S0 gClean23209 hReal,
        show gamma interp' S0 gClean23209 zeroSalt = zeroSaltBytes from gamma_literalToBytes_eq _ _ _ _,
        gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes from gamma_literalToBytes_eq _ _ _ _,
        hdh1_g, hdh2_g, hdh3_g, hss0_g, eq_pqPrk]
  have mPqPrk : MemoDisj39 interp' S0 gClean23209
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2)) := by
    unfold hmac DY.Libsignal.PQXDH.pqxdhIkm
    refine memoDisj39_kdf hReal mZero mIkm ?_
    rw [show gamma interp' S0 gClean23209 zeroSalt = zeroSaltBytes from gamma_literalToBytes_eq _ _ _ _,
        gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes from gamma_literalToBytes_eq _ _ _ _,
        hdh1_g, hdh2_g, hdh3_g, hss0_g, eq_pqPrk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mPqLbl : MemoDisj39 interp' S0 gClean23209 DY.Libsignal.PQXDH.pqxdhLabel :=
    mLitStr _ hA.2.2.1
  have hpqLbl_g : gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLabelBytes :=
    hLitStr_g _
  have mRk0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.rk := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2))
      (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 1)))
    refine memoDisj39_kdf hReal mPqPrk
      (memoDisj39_concat mPqLbl (mLitByte 1)
        (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1)
          (by rw [hlb1]; intro c hc; simp at hc; subst hc; decide)))) ?_
    rw [hpqPrk_g, gamma_concat, hpqLbl_g, hlb1, eq_keysRk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mCk0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.ck := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2))
      (DY.Concat.concat o1Pure.keys.rk (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 2))))
    refine memoDisj39_kdf hReal mPqPrk
      (memoDisj39_concat mRk0
        (memoDisj39_concat mPqLbl (mLitByte 2)
          (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1)
            (by rw [hlb2]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [hrk0, eq_rk0_23209, gamma_concat, hpqLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega)
          (by rw [hrk0, eq_rk0_23209, gamma_concat, hpqLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [hpqPrk_g, gamma_concat, gamma_concat, hrk0, eq_rk0_23209, hpqLbl_g, hlb2, eq_keysCk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mPqr0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.pqr := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2))
      (DY.Concat.concat o1Pure.keys.ck (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 3))))
    refine memoDisj39_kdf hReal mPqPrk
      (memoDisj39_concat mCk0
        (memoDisj39_concat mPqLbl (mLitByte 3)
          (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1)
            (by rw [hlb3]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [hck0, eq_ck0_23209, gamma_concat, hpqLbl_g, hlb3]; simp only [List.length_append, List.length_singleton]; omega)
          (by rw [hck0, eq_ck0_23209, gamma_concat, hpqLbl_g, hlb3]; simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [hpqPrk_g, gamma_concat, gamma_concat, hck0, eq_ck0_23209, hpqLbl_g, hlb3, eq_keysPqr]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  -- Alice & Bob serialized IKs
  have mSerA : MemoDisj39 interp' S0 gClean23209 stA0Pure.myIk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC,
      DY.Libsignal.PQXDH.ecKeyType]
    refine memoDisj39_concat (mLitByte 5) mPk0
      (bytesDisj39_of_len_ne (by rw [hlb5, hpk0, eq_ikAPk]; simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hlb5, hpk0, eq_ikAPk]; simp only [List.length_append, List.length_singleton]; omega))
  have mSerB : MemoDisj39 interp' S0 gClean23209 stA0Pure.peerIk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC,
      DY.Libsignal.PQXDH.ecKeyType]
    refine memoDisj39_concat (mLitByte 5) mPk5
      (bytesDisj39_of_len_ne (by rw [hlb5, hpk5, eq_ikBPk]; simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hlb5, hpk5, eq_ikBPk]; simp only [List.length_append, List.length_singleton]; omega))
  -- `stA0Pure` fields (`rk`, `cks`, `sid`, `spqr`)
  have mWrLbl : MemoDisj39 interp' S0 gClean23209 (lit "WhisperRatchet") :=
    mLitStr "WhisperRatchet" hA.2.2.2.1
  have hWrLbl_g : gamma interp' S0 gClean23209 (lit "WhisperRatchet") = whisperRatchetBytes :=
    hLitStr_g "WhisperRatchet"
  have hstA0Prk_g : gamma interp' S0 gClean23209
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32))) = lit_stA0Prk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hrk0, eq_rk0_23209, hdhInit_g, eq_stA0Prk]
  have mStA0Prk : MemoDisj39 interp' S0 gClean23209
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32))) := by
    unfold hmac
    refine memoDisj39_kdf hReal mRk0 mDhInit ?_
    rw [hrk0, eq_rk0_23209, hdhInit_g, eq_stA0Prk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mStA0Rk : MemoDisj39 interp' S0 gClean23209 stA0Pure.rk := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)))
      (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
    refine memoDisj39_kdf hReal mStA0Prk
      (memoDisj39_concat mWrLbl (mLitByte 1)
        (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1)
          (by rw [hlb1]; intro c hc; simp at hc; subst hc; decide)))) ?_
    rw [hstA0Prk_g, gamma_concat, hWrLbl_g, hlb1, eq_stA0Rk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mStA0Cks : MemoDisj39 interp' S0 gClean23209 stA0Pure.cks := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)))
      (DY.Concat.concat stA0Pure.rk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2))))
    refine memoDisj39_kdf hReal mStA0Prk
      (memoDisj39_concat mStA0Rk
        (memoDisj39_concat mWrLbl (mLitByte 2)
          (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1)
            (by rw [hlb2]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [hstA0_rk, eq_rkA0_23209, gamma_concat, hWrLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega)
          (by rw [hstA0_rk, eq_rkA0_23209, gamma_concat, hWrLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [hstA0Prk_g, gamma_concat, gamma_concat, hstA0_rk, eq_rkA0_23209, hWrLbl_g, hlb2, eq_stA0Cks]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mStA0Sid : MemoDisj39 interp' S0 gClean23209 stA0Pure.sid := by
    dsimp only [stA0Pure, aliceSt]
    refine memoDisj39_concat mPk24 mRk0 ?_
    rw [hpk24, eq_dhsAPk, hrk0, eq_rk0_23209]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mSpqrA2B : MemoDisj39 interp' S0 gClean23209 spqrA2B :=
    memoDisj39_lit _ (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.1)
  have mSpqrB2A : MemoDisj39 interp' S0 gClean23209 spqrB2A :=
    memoDisj39_lit _ (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.2.1)
  have mSpqrIdx1 : MemoDisj39 interp' S0 gClean23209 (DY.Spqr.encodeSpqrIndexTerm 1) :=
    memoDisj39_lit _ (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.2.2)
  have mSpqrA0 : MemoDisj39 interp' S0 gClean23209 stA0Pure.spqr :=
    memoDisj39_spqrInit mPqr0 mSpqrA2B
  have mKey0 : MemoDisj39 interp' S0 gClean23209 key0Pure :=
    memoDisj39_spqrChainKey mPqr0 mSpqrA2B mSpqrIdx1
  have mPqMsg1 : MemoDisj39 interp' S0 gClean23209 (pqMsg1Pure 64) :=
    memoDisj39_spqrSendMsg mSpqrA0 m32
  have mSpqrA1 : MemoDisj39 interp' S0 gClean23209 (stA1Pure 64).spqr :=
    memoDisj39_spqrSendState mSpqrA0 m32
  have mSpqrB1 : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).spqr :=
    memoDisj39_spqrRecvState (memoDisj39_spqrInit mPqr0 mSpqrB2A) mPqMsg1
  -- `stA1Pure.cks`, `seed1`, `trMsgKeys`, `encMsg1Pure`
  have mStA1Cks : MemoDisj39 interp' S0 gClean23209 (stA1Pure 64).cks := by
    dsimp only [stA1Pure, encSt, kdfCk, hmac]
    refine memoDisj39_kdf hReal mStA0Cks (mLitByte 2) ?_
    rw [hstA0_cks, eq_cksA0_23209, hlb2, eq_stA1Cks]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have hseed1_g : gamma interp' S0 gClean23209 (kdfCk stA0Pure.cks).2 = lit_seed1 := by
    dsimp only [kdfCk]
    rw [gamma_hmac_real S0 gClean23209 hReal, hstA0_cks, eq_cksA0_23209, hlb1, eq_seed1]
  have mSeed1 : MemoDisj39 interp' S0 gClean23209 (kdfCk stA0Pure.cks).2 := by
    dsimp only [kdfCk, hmac]
    refine memoDisj39_kdf hReal mStA0Cks (mLitByte 1) ?_
    rw [hstA0_cks, eq_cksA0_23209, hlb1, eq_seed1]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mWmkLbl : MemoDisj39 interp' S0 gClean23209 (lit "WhisperMessageKeys") :=
    mLitStr "WhisperMessageKeys" hA.2.2.2.2.1
  have hWmkLbl_g : gamma interp' S0 gClean23209 (lit "WhisperMessageKeys") =
      localWhisperMessageKeysBytes := hLitStr_g "WhisperMessageKeys"
  have htg40_prk_g : gamma interp' S0 gClean23209 (hmac key0Pure (kdfCk stA0Pure.cks).2) =
      lit_tg40_prk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hkey0, eq_salt1, hseed1_g, eq_tg40_prk]
  have mTg40Prk : MemoDisj39 interp' S0 gClean23209 (hmac key0Pure (kdfCk stA0Pure.cks).2) := by
    unfold hmac
    refine memoDisj39_kdf hReal mKey0 mSeed1 ?_
    rw [hkey0, eq_salt1, hseed1_g, eq_tg40_prk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have htg40_ck_g : gamma interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey = lit_tg40_ck := by
    dsimp only [trMsgKeys, hkdfBlock1]
    rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, hWmkLbl_g,
        hlb1, eq_tg40_ck]
  have mTg40Ck : MemoDisj39 interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac key0Pure (kdfCk stA0Pure.cks).2)
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
    refine memoDisj39_kdf hReal mTg40Prk
      (memoDisj39_concat mWmkLbl (mLitByte 1)
        (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1)
          (by rw [hlb1]; intro c hc; simp at hc; subst hc; decide)))) ?_
    rw [htg40_prk_g, gamma_concat, hWmkLbl_g, hlb1, eq_tg40_ck]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have htg40_mk_g : gamma interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey = lit_tg40_mk := by
    dsimp only [trMsgKeys, hkdfBlock2]
    rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 (hkdfBlock1 _ _) = lit_tg40_ck from htg40_ck_g,
        hWmkLbl_g, hlb2, eq_tg40_mk]
  have mTg40Mk : MemoDisj39 interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac key0Pure (kdfCk stA0Pure.cks).2)
      (DY.Concat.concat (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
    refine memoDisj39_kdf hReal mTg40Prk
      (memoDisj39_concat mTg40Ck
        (memoDisj39_concat mWmkLbl (mLitByte 2)
          (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1)
            (by rw [hlb2]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [htg40_ck_g, gamma_concat, hWmkLbl_g, hlb2]
              simp only [List.length_append, List.length_singleton]; omega)
          (by rw [htg40_ck_g, gamma_concat, hWmkLbl_g, hlb2]
              simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [htg40_prk_g, gamma_concat, gamma_concat, htg40_ck_g, hWmkLbl_g, hlb2, eq_tg40_mk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have htg40_iv_g : gamma interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv = lit_tg40_iv := by
    dsimp only [trMsgKeys, hkdfBlock3]
    rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 (hkdfBlock2 _ _) = lit_tg40_mk from htg40_mk_g,
        hWmkLbl_g, hlb3, eq_tg40_iv]
  have mTg40Iv : MemoDisj39 interp' S0 gClean23209
      (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv := by
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac key0Pure (kdfCk stA0Pure.cks).2)
      (DY.Concat.concat (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))))
    refine memoDisj39_kdf hReal mTg40Prk
      (memoDisj39_concat mTg40Mk
        (memoDisj39_concat mWmkLbl (mLitByte 3)
          (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1)
            (by rw [hlb3]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [htg40_mk_g, gamma_concat, hWmkLbl_g, hlb3]
              simp only [List.length_append, List.length_singleton]; omega)
          (by rw [htg40_mk_g, gamma_concat, hWmkLbl_g, hlb3]
              simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [htg40_prk_g, gamma_concat, gamma_concat, htg40_mk_g, hWmkLbl_g, hlb3, eq_tg40_iv]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mCt1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.ciphertext := by
    dsimp only [encSig1Pure, encSig]
    refine memoDisj39_symEnc hReal
      (by rw [htg40_ck_g]; exact hl_tg40_ck)
      (by rw [htg40_iv_g, hl_tg40_iv]; omega)
      mTg40Ck mTg40Iv m31 ?_
    have hct_eq : aesCbcEncryptFast (gamma interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey)
        (gamma interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv)
        (gamma interp' S0 gClean23209 (tRnd 31 32)) = ct0_23209 := by
      have h1 := Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_symEnc_real S0 gClean23209 hReal
        (k := (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey)
        (iv := (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv)
        (m := tRnd 31 32)
        (by rw [htg40_ck_g]; exact hl_tg40_ck)
        (by rw [htg40_iv_g, hl_tg40_iv]; omega)
      exact h1.symm.trans hct1
    rw [hct_eq]
    exact bytesDisj39_of_len_ne (by omega) (by omega)
  have mWire1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.wire := by
    change MemoDisj39 interp' S0 gClean23209
      (DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion (dhPk (tRnd 24 32)) 0 0
        (encSig1Pure 64).2.ciphertext (pqMsg1Pure 64) DY.TrWire.canonicalVariation)
    refine memoDisj39_trWireMsg _ _ _ _ _ _ _ mPk24 mCt1 mPqMsg1 ?_
    change BytesDisj39 (gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire)
    rw [hwire1, eq_wire1]
    exact bytesDisj39_of_len_ne (by omega) (by omega)
  have hSerA_g : gamma interp' S0 gClean23209 stA0Pure.myIk = 0x05#8 :: lit_ikAPk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC,
      DY.Libsignal.PQXDH.ecKeyType]
    rw [gamma_concat, hlb5, hpk0, eq_ikAPk]; rfl
  have hSerB_g : gamma interp' S0 gClean23209 stA0Pure.peerIk = 0x05#8 :: lit_ikBPk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC,
      DY.Libsignal.PQXDH.ecKeyType]
    rw [gamma_concat, hlb5, hpk5, eq_ikBPk]; rfl
  have mMac1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.mac := by
    change MemoDisj39 interp' S0 gClean23209
      (computeMac (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
        stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire)
    unfold computeMac hmac
    refine memoDisj39_trunc8 (memoDisj39_kdf hReal mTg40Mk
      (memoDisj39_concat mSerA
        (memoDisj39_concat mSerB mWire1
          (bytesDisj39_of_len_ne
            (by rw [hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)
            (by rw [hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)))
        (bytesDisj39_of_len_ne
          (by rw [hSerA_g, gamma_concat, hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)
          (by rw [hSerA_g, gamma_concat, hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega))) ?_)
    rw [htg40_mk_g, gamma_concat, gamma_concat, hSerA_g, hSerB_g, hwire1, eq_wire1, eq_tg40_fmac]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mEncMsg1 : MemoDisj39 interp' S0 gClean23209 (encMsg1Pure 64) := by
    change MemoDisj39 interp' S0 gClean23209 (DY.Concat.concat (encSig1Pure 64).2.wire (encSig1Pure 64).2.mac)
    refine memoDisj39_concat mWire1 mMac1 ?_
    rw [hwire1, eq_wire1, hmac1]
    exact bytesDisj39_of_len_ne
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  -- `stB1Pure 64` fields (`rkB1`, `cksB1`, `sid`, `cB'Pure`)
  have hstBPrk_g : gamma interp' S0 gClean23209
      (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) = lit_stBPrk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hstA0_rk, eq_rkA0_23209, hdhBob_g, eq_stBPrk]
  have mStBPrk : MemoDisj39 interp' S0 gClean23209
      (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) := by
    unfold hmac
    refine memoDisj39_kdf hReal mStA0Rk mDhBob ?_
    rw [hstA0_rk, eq_rkA0_23209, hdhBob_g, eq_stBPrk]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have hstB1Rk_eq : (stB1Pure 64).rk =
      hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
        (lit "WhisperRatchet") := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]
    rw [stA0Pure_rk_comm]; rfl
  have hstB1Cks_eq : (stB1Pure 64).cks =
      hkdfBlock2 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
        (lit "WhisperRatchet") := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]
    rw [stA0Pure_rk_comm]; rfl
  have hstB1Rk_g : gamma interp' S0 gClean23209 (stB1Pure 64).rk = lit_rkB1 := by
    rw [hstB1Rk_eq]; unfold hkdfBlock1
    rw [gamma_hmac_real S0 gClean23209 hReal, hstBPrk_g, gamma_concat, hWrLbl_g, hlb1, eq_rkB1]
  have mStB1Rk : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).rk := by
    rw [hstB1Rk_eq]
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
      (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
    refine memoDisj39_kdf hReal mStBPrk
      (memoDisj39_concat mWrLbl (mLitByte 1)
        (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1)
          (by rw [hlb1]; intro c hc; simp at hc; subst hc; decide)))) ?_
    rw [hstBPrk_g, gamma_concat, hWrLbl_g, hlb1, eq_rkB1]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have mStB1Cks : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).cks := by
    rw [hstB1Cks_eq]
    change MemoDisj39 interp' S0 gClean23209 (DY.KdfExtract.kdfExtract
      (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
      (DY.Concat.concat (hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) (lit "WhisperRatchet"))
        (DY.Concat.concat (lit "WhisperRatchet") (litByte 2))))
    refine memoDisj39_kdf hReal mStBPrk
      (memoDisj39_concat (hstB1Rk_eq ▸ mStB1Rk)
        (memoDisj39_concat mWrLbl (mLitByte 2)
          (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1)
            (by rw [hlb2]; intro c hc; simp at hc; subst hc; decide))))
        (bytesDisj39_of_len_ne
          (by rw [← hstB1Rk_eq, hstB1Rk_g, gamma_concat, hWrLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega)
          (by rw [← hstB1Rk_eq, hstB1Rk_g, gamma_concat, hWrLbl_g, hlb2]; simp only [List.length_append, List.length_singleton]; omega))) ?_
    rw [hstBPrk_g, gamma_concat, gamma_concat, ← hstB1Rk_eq, hstB1Rk_g, hWrLbl_g, hlb2, eq_cksB1]
    exact bytesDisj39_of_mem (by simp [concrete39Lit])
  have hstB1Sid_eq : (stB1Pure 64).sid = stA0Pure.sid := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0, stA0Pure, aliceSt, encSig]
    rw [x25519Key_dhPk_eq]
  -- `tMut3_23209` memo classification (`MemoDisj39` + `assumedInjective` ∈ `inj39Bytes`)
  have mMut3_and_inj :
      ∀ y ∈ (gamma' interp' S0 gClean23209 tMut3_23209).memo,
        ((∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2) ∧
         (y.2.2 ∉ pk39Bytes ∨
          ∃ s ∈ n39DhKeys, y.2.2 = gamma interp' S0 gClean23209 (dhPk s) ∧
            y.2.1 = (gamma' interp' S0 gClean23209 (dhPk s)).shape)) ∧
        (assumedInjective y.1 = true → y.2.2 ∈ inj39Bytes) := by
    intro y hy
    unfold tMut3_23209 at hy
    rw [gamma'_concat] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with hy0 | hw | hm
    · rw [hy0]
      refine ⟨?_, fun hai => by rw [assumedInjective_concat] at hai; cases hai⟩
      have hbody : gamma interp' S0 gClean23209 wMut3_23209 ++ gamma interp' S0 gClean23209 (litOf mac3Fast_n39) =
          body3Fast_n39 := by
        have hw_g : gamma interp' S0 gClean23209 wMut3_23209 = wire3Fast_n39 := by
          unfold wMut3_23209 gamma; rw [gamma'_trWireMsg]
          dsimp only [node]
          have ha0 : gClean23209.addr (DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
              (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation) = [] := by
            dsimp only [gClean23209]
            rw [Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real.isVer4Wire_trWireMsg]; rfl
          change DY.Libsignal.Composed.Refinement.trWireBytes (gClean23209.addr _) _
            { version := 0, ratchetKey := gamma interp' S0 gClean23209 (dhPk (tRnd 24 32)),
              counter := 1, previousCounter := 0,
              ciphertext := gamma interp' S0 gClean23209 (litOf ct3Fast_n39) }
            (gamma interp' S0 gClean23209 (litOf pq3Fast_n39)) = wire3Fast_n39
          rw [ha0, hpk24, eq_dhsAPk,
              show gamma interp' S0 gClean23209 (litOf ct3Fast_n39) = ct3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl,
              show gamma interp' S0 gClean23209 (litOf pq3Fast_n39) = pq3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl]
          exact eq_wire3Fast_n39
        rw [hw_g, show gamma interp' S0 gClean23209 (litOf mac3Fast_n39) = mac3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl]
        exact eq_body3Fast_n39
      have hb' : BytesDisj39 body3Fast_n39 := bytesDisj39_of_len_ne (by omega) (by omega)
      dsimp only
      change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ (gamma interp' S0 gClean23209 wMut3_23209 ++ gamma interp' S0 gClean23209 (litOf mac3Fast_n39))) ∧
        ((gamma interp' S0 gClean23209 wMut3_23209 ++ gamma interp' S0 gClean23209 (litOf mac3Fast_n39)) ∉ pk39Bytes ∨ _)
      rw [hbody]; exact ⟨hb'.1, Or.inl hb'.2⟩
    · unfold wMut3_23209 at hw
      rw [gamma'_trWireMsg] at hw
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hw
      rcases hw with hw0 | hrk | hct | hpq
      · rw [hw0]
        refine ⟨?_, fun hai => by rw [assumedInjective_trWireMsg] at hai; cases hai⟩
        have ha0 : gClean23209.addr (DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
            (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation) = [] := by
          dsimp only [gClean23209]
          rw [Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real.isVer4Wire_trWireMsg]; rfl
        have hw_g : DY.Libsignal.Composed.Refinement.trWireBytes
            (gClean23209.addr (DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
              (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation))
            DY.TrWire.canonicalVariation
            { version := (0 : UInt8).toNat
              ratchetKey := (gamma' interp' S0 gClean23209 (dhPk (tRnd 24 32))).bytes
              counter := (1 : UInt32).toNat
              previousCounter := (0 : UInt32).toNat
              ciphertext := (gamma' interp' S0 gClean23209 (litOf ct3Fast_n39)).bytes }
            (gamma' interp' S0 gClean23209 (litOf pq3Fast_n39)).bytes = wire3Fast_n39 := by
          rw [ha0]
          change DY.Libsignal.Composed.Refinement.trWireBytes [] _
            { version := 0, ratchetKey := gamma interp' S0 gClean23209 (dhPk (tRnd 24 32)),
              counter := 1, previousCounter := 0,
              ciphertext := gamma interp' S0 gClean23209 (litOf ct3Fast_n39) }
            (gamma interp' S0 gClean23209 (litOf pq3Fast_n39)) = wire3Fast_n39
          rw [hpk24, eq_dhsAPk,
              show gamma interp' S0 gClean23209 (litOf ct3Fast_n39) = ct3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl,
              show gamma interp' S0 gClean23209 (litOf pq3Fast_n39) = pq3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl]
          exact eq_wire3Fast_n39
        have hb' : BytesDisj39 wire3Fast_n39 := bytesDisj39_of_len_ne (by omega) (by omega)
        dsimp only
        change (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ DY.Libsignal.Composed.Refinement.trWireBytes _ _ _ _) ∧
          (DY.Libsignal.Composed.Refinement.trWireBytes _ _ _ _ ∉ pk39Bytes ∨ _)
        rw [hw_g]; exact ⟨hb'.1, Or.inl hb'.2⟩
      · refine ⟨mPk24 y hrk, fun _ => ?_⟩
        rw [gamma'_dhPk_real S0 gClean23209 hReal (hr24.symm ▸ hl24)] at hrk
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hrk
        rcases hrk with rfl | h24'
        · change x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 24 32)) ∈ inj39Bytes
          rw [hr24]; change dhsAPub_23209 ∈ inj39Bytes; rw [eq_dhsAPk]; simp [inj39Bytes, pk39Bytes]
        · change y ∈ (gamma' interp' S0 gClean23209 (randTerm 24 32)).memo at h24'
          rw [gamma'_randTerm_nz interp' S0 gClean23209 (by decide)] at h24'
          simp only [node, List.flatMap_nil, List.mem_singleton] at h24'
          subst h24'
          change rngDhsFast ∈ inj39Bytes; simp [inj39Bytes]
      · rw [gamma'_litOf] at hct
        simp only [node, List.flatMap_nil, List.mem_singleton] at hct
        subst hct
        have hb' : BytesDisj39 ct3Fast_n39 := bytesDisj39_of_len_ne (by omega) (by omega)
        exact ⟨⟨hb'.1, Or.inl hb'.2⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
      · rw [gamma'_litOf] at hpq
        simp only [node, List.flatMap_nil, List.mem_singleton] at hpq
        subst hpq
        have hb' : BytesDisj39 pq3Fast_n39 := bytesDisj39_of_len_ne (by omega) (by omega)
        exact ⟨⟨hb'.1, Or.inl hb'.2⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
    · rw [gamma'_litOf] at hm
      simp only [node, List.flatMap_nil, List.mem_singleton] at hm
      subst hm
      have hb' : BytesDisj39 mac3Fast_n39 := bytesDisj39_of_len_ne (by omega) (by omega)
      exact ⟨⟨hb'.1, Or.inl hb'.2⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
  -- Proxy roots of storedStates (`stA0Pure`, `stA1Pure 64`, `stB1Pure 64`)
  have mStRoots : ∀ ls ∈ storedStates r0 (t9Clean 64),
      (∀ p ∈ trStateProxyRoots ls, MemoDisj39 interp' S0 gClean23209 p) ∧
      gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ∈ anchor39Keys := by
    rw [storedStates_t9Clean ha hb hopk]
    have hancA : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 o1Pure.keys.ck ∈ anchor39Keys
      rw [hck0, eq_ck0_23209]; simp [anchor39Keys]
    have hancB : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"bob", stB1Pure 64⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 (cB'Pure 64).chainKey ∈ anchor39Keys
      rw [cB'Pure_chainKey_eq, hstA1_cks, eq_cksA1_23209]; simp [anchor39Keys]
    have hProxyHelper : ∀ (ls : DY.PersistentLocalState.LocalState TRState),
        (ls.participant = "alice" ∨ ls.participant = "bob") →
        (ls.state.peer = "alice" ∨ ls.state.peer = "bob") →
        (∀ c ∈ ls.state.recv, c.rIdx < 20) →
        (∀ t ∈ [ls.state.myIk, ls.state.peerIk, ls.state.rk, ls.state.dhs, ls.state.cks,
            ls.state.sid, ls.state.spqr] ++
            ls.state.recv.flatMap (fun c => [c.ratchetKey, c.chainKey]),
          MemoDisj39 interp' S0 gClean23209 t) →
        ∀ p ∈ trStateProxyRoots ls, MemoDisj39 interp' S0 gClean23209 p := by
      intro ls hp1 hp2 hrc hcore p hp
      have hancM : MemoDisj39 interp' S0 gClean23209 (stateAnchorPair ls).1 ∧
          MemoDisj39 interp' S0 gClean23209 (stateAnchorPair ls).2 := by
        unfold stateAnchorPair
        cases hgl : ls.state.recv.getLast? with
        | none =>
          exact ⟨hcore _ (by simp), memoDisj39_lit .empty (bytesDisj39_of_len_ne (by simp [ofByteArray]) (by simp [ofByteArray]))⟩
        | some cLast =>
          have hc : cLast ∈ ls.state.recv := List.mem_of_getLast? hgl
          exact ⟨hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hc, by simp⟩)),
            memoDisj39_recvTailTerm cLast (hrc cLast hc)⟩
      unfold trStateProxyRoots at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
      rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact (memoDisj39_bool_mem true h).1
      · exact (memoDisj39_bool_mem false h).1
      · rcases hp1 with h' | h' <;> rw [h'] at h
        · exact memoDisj39_slowString_ascii "alice" hA.1 h
        · exact memoDisj39_slowString_ascii "bob" hA.2.1 h
      · rcases hp2 with h' | h' <;> rw [h'] at h
        · exact memoDisj39_slowString_ascii "alice" hA.1 h
        · exact memoDisj39_slowString_ascii "bob" hA.2.1 h
      · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact (memoDisj39_uint32_mem _ h).1
      · exact (memoDisj39_uint32_mem _ h).1
      · subst h; exact hcore _ (by simp)
      · exact (memoDisj39_slowNat_mem _ h).1
      · rcases h with rfl | rfl | rfl | rfl
        · exact hcore _ (by simp)
        · exact memoDisj39_lit .empty (bytesDisj39_of_len_ne (by simp [ofByteArray]) (by simp [ofByteArray]))
        · exact hancM.1
        · exact hancM.2
      · obtain ⟨c, hc, hcm⟩ := h
        rcases hcm with ((rfl | rfl) | h1) | h2
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))
        · exact (memoDisj39_uint32_mem _ h1).1
        · exact (memoDisj39_slowNat_mem _ h2).1
    intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · refine ⟨hProxyHelper _ (Or.inl rfl) (Or.inr rfl)
        (fun c hc => by simp [stA0Pure, aliceSt] at hc; subst hc; decide) ?_, hancA⟩
      intro t ht
      simp only [stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      · exact mSerA
      · exact mSerB
      · exact mStA0Rk
      · exact m24
      · exact mStA0Cks
      · exact mStA0Sid
      · exact mSpqrA0
      · exact mPk10
      · exact mCk0
    · refine ⟨hProxyHelper _ (Or.inl rfl) (Or.inr rfl)
        (fun c hc => by simp [stA1Pure, encSt, stA0Pure, aliceSt] at hc; subst hc; decide) ?_, hancA⟩
      intro t ht
      simp only [stA1Pure, encSt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrec
      · exact mSerA
      · exact mSerB
      · exact mStA0Rk
      · exact m24
      · exact mStA1Cks
      · exact mStA0Sid
      · exact mSpqrA1
      · simp only [stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hrec
        rcases hrec with rfl | rfl
        · exact mPk10
        · exact mCk0
    · refine ⟨hProxyHelper _ (Or.inr rfl) (Or.inl rfl)
        (fun c hc => by simp [stB1Pure, cB'Pure] at hc; subst hc; decide) ?_, hancB⟩
      intro t ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
      · exact mSerB
      · exact mSerA
      · exact mStB1Rk
      · exact m38
      · exact mStB1Cks
      · rw [hstB1Sid_eq]; exact mStA0Sid
      · exact mSpqrB1
      · simp only [stB1Pure, List.mem_singleton] at hc; subst hc
        rcases hcm with rfl | rfl
        · exact mPk24
        · rw [cB'Pure_chainKey_eq]; exact mStA1Cks
  -- Unpack `cert_extra39`
  have hcert := cert_extra39
  unfold checkExtra39Bool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨_, _⟩, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hcert
  have hPk38_lit : gamma interp' S0 gClean23209 (dhPk (tRnd 38 32)) = lit_dhsBPk := by
    rw [gamma_dhPk_real S0 gClean23209 hReal (hr38.symm ▸ hl38), h38_fast, eq_dhsBPk]
  have hDhInPk : ∀ s ∈ n39DhKeys, gamma interp' S0 gClean23209 (dhPk s) ∈ pk39Bytes := by
    intro s hs; simp only [n39DhKeys, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpk0, eq_ikAPk]; simp [pk39Bytes]
    · rw [hpk5, eq_ikBPk]; simp [pk39Bytes]
    · rw [hpk10, eq_spkBPk]; simp [pk39Bytes]
    · change gamma interp' S0 gClean23209 o1Pure.ek ∈ pk39Bytes; rw [hpk22, eq_ekPk]; simp [pk39Bytes]
    · rw [hpk24, eq_dhsAPk]; simp [pk39Bytes]
    · rw [hPk38_lit]; simp [pk39Bytes]
  have hDhInj : ∀ s₁ ∈ n39DhKeys, ∀ s₂ ∈ n39DhKeys,
      gamma interp' S0 gClean23209 (dhPk s₁) = gamma interp' S0 gClean23209 (dhPk s₂) → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hgam
    have hpk22' : gamma interp' S0 gClean23209 (dhPk (tRnd 22 32)) = ekAPub_23209 := hpk22
    simp only [n39DhKeys, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (try rw [hpk0, eq_ikAPk] at hgam
         try rw [hpk5, eq_ikBPk] at hgam
         try rw [hpk10, eq_spkBPk] at hgam
         try rw [hpk22', eq_ekPk] at hgam
         try rw [hpk24, eq_dhsAPk] at hgam
         try rw [hPk38_lit] at hgam
         exact absurd (congrArg List.head? hgam) (by decide))
  have hAllMemo :
      ∀ y ∈ (prefixTerms r0 (t9Clean 64) (visClean5 64) ++ [tMut3_23209]).flatMap
        (fun t => (gamma' interp' S0 gClean23209 t).memo),
        (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2) ∧
        (y.2.2 ∉ pk39Bytes ∨
          ∃ s ∈ n39DhKeys, y.2.2 = gamma interp' S0 gClean23209 (dhPk s) ∧
            y.2.1 = (gamma' interp' S0 gClean23209 (dhPk s)).shape) := by
    intro y hy
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      rw [sendTerms_visClean5, storedSecrets_t9Clean, plaintextTerms_visClean5] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
        rcases hsend with rfl | rfl | rfl
        · exact mPk22 y hmy
        · exact mCt0 y hmy
        · exact mEncMsg1 y hmy
      · rcases serialize_localTR_memo interp' S0 gClean23209 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsuf⟩
        · exact (mStRoots ls hls).1 p hp y hmp
        · refine ⟨fun e he heq => ?_, Or.inl fun hpk => ?_⟩
          · rw [← heq] at hsuf
            have hni := not_isInfix_of_bool (eq_false_of_not_eq_true (hExAnc e he _ (mStRoots ls hls).2))
            exact not_isSuffix_of_not_isInfix hni hsuf
          · have hni := not_isInfix_of_bool (eq_false_of_not_eq_true
              ((hInjEx y.2.2 (List.mem_append_left _ hpk)).1.1.2 _ (mStRoots ls hls).2))
            exact not_isSuffix_of_not_isInfix hni hsuf
      · simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hsec
        rcases hsec with rfl | rfl | rfl | rfl
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inl rfl) m0
            (by change gamma interp' S0 gClean23209 (tRnd 0 32) ∈ anchor39Keys; rw [hr0]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m5
            (by change gamma interp' S0 gClean23209 (tRnd 5 32) ∈ anchor39Keys; rw [hr5]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m10
            (by change gamma interp' S0 gClean23209 (tRnd 10 32) ∈ anchor39Keys; rw [hr10]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m16
            (by change gamma interp' S0 gClean23209 (tRnd 16 64) ∈ anchor39Keys; rw [hr16]; simp [anchor39Keys]) y hmy
      · simp only [List.mem_singleton] at hpt; subst hpt
        exact m31 y hmy
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy_new
      exact (mMut3_and_inj y hy_new).1
  have hInjDisj : ∀ {b : HwBytes}, b ∈ inj39Bytes →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ (e.2.2 <:+ b)) ∧
      (∀ ls ∈ storedStates r0 (t9Clean 64),
        ¬ ((gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ++
            gamma interp' S0 gClean23209 (stateAnchorPair ls).2) <:+ b)) ∧
      b.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, b ≠ lb) := by
    intro b hb_in
    have h1 := hInjEx b hb_in
    refine ⟨fun e he hsub => ?_, fun ls hls => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    · have h2 := eq_false_of_not_eq_true (h1.1.1.1 e he)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have hni := not_isInfix_of_bool (eq_false_of_not_eq_true (h1.1.1.2 _ (mStRoots ls hls).2))
      exact not_isSuffix_of_not_isInfix hni
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (1) `∀ e ∈ extraLeaves, ∀ y ∈ allMemo0, e.2.2 ≠ y.2.2`
    intro e he y hy
    have hy' : y ∈ (prefixTerms r0 (t9Clean 64) (visClean5 64) ++ [tMut3_23209]).flatMap
        (fun t => (gamma' interp' S0 gClean23209 t).memo) := by rw [List.flatMap_append]; exact hy
    exact (hAllMemo y hy').1 e he
  · -- (2) `∀ e ∈ extraLeaves, ∀ ls ∈ storedStates, ¬ IsSuffix (anchor ls) e.2.2`
    intro e he ls hls
    have hni := not_isInfix_of_bool (eq_false_of_not_eq_true (hExAnc e he _ (mStRoots ls hls).2))
    exact not_isSuffix_of_not_isInfix hni
  · -- (3) Pairwise non-suffix among `extraLeaves`
    intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      have hf := eq_false_of_not_eq_true h
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf
      exact absurd hdrop hf
  · -- (4) Extra leaves length ≠ 1 and ∉ `shiftPqxdhSerNameBytes`
    intro e he
    have h1 := hExLit e he
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
  · -- (5) `inj39Bytes` disjoint from extra leaves, anchors, len 1, names
    intro y hy hinj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact hInjDisj ((mMut3_and_inj y hy).2 hinj)
  · -- `DhKeysDisjoint` (1)
    intro s hs y hy hbytes
    rcases (hAllMemo y hy).2 with hnot | ⟨s', hs', heq_b, heq_sh⟩
    · exact absurd (hbytes ▸ hDhInPk s hs) hnot
    · have hss : s = s' := hDhInj s hs s' hs' (hbytes.trans heq_b)
      rw [hss, heq_sh]
  · -- `DhKeysDisjoint` (2)
    intro s₁ hs₁ s₂ hs₂ hbytes
    rw [hDhInj s₁ hs₁ s₂ hs₂ hbytes]
  · -- `DhKeysDisjoint` (3)
    intro s hs
    exact hInjDisj (List.mem_append_left _ (hDhInPk s hs))

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper
