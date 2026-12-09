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
import BugInjection.Proofs.Binary.NodesMemoCommon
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

open BugInjection.Proofs.Binary.NodesMemoCommon
  (MemoAll dhFlipKeysOk_createChain_dhPk eq_false_of_not_eq_true memoAll_agree_dhPk
   memoAll_bool_serialize memoAll_concat memoAll_dhPk memoAll_hkdfBlock1 memoAll_hkdfBlock2
   memoAll_hkdfBlock3 memoAll_kdf memoAll_kemEncap_fst memoAll_kemEncap_snd memoAll_kemPk
   memoAll_lit memoAll_litOf memoAll_rand memoAll_recvTailTerm memoAll_serialize_pqxdh
   memoAll_slowNat_serialize memoAll_slowString_serialize memoAll_spqrChainKey memoAll_spqrInit
   memoAll_spqrRecvState memoAll_spqrSendMsg memoAll_spqrSendState memoAll_symEnc memoAll_trWireMsg
   memoAll_trunc8 memoAll_uint32_serialize)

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

/-! ## 4. Structural `MemoDisj39` Helpers & Concrete Length Certificates -/

private def AllAscii (b : HwBytes) : Prop := ∀ c ∈ b, c.toNat < 128

private def BytesDisj39 (b : HwBytes) : Prop :=
  (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ b) ∧ b ∉ pk39Bytes

private def P39 (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (y : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2) ∧
  (y.2.2 ∉ pk39Bytes ∨
    ∃ s ∈ n39DhKeys, y.2.2 = gamma interp' S0 g0 (dhPk s) ∧
      y.2.1 = (gamma' interp' S0 g0 (dhPk s)).shape)

private abbrev MemoDisj39 (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g0 : Ghost) (t : DY.Bytes) : Prop :=
  MemoAll (P39 interp' S0 g0) interp' S0 g0 t

private theorem p39_of_bytesDisj39 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {t sh : DY.Bytes} {b : HwBytes} (hb : BytesDisj39 b) :
    P39 interp' S0 g0 (t, sh, b) := ⟨hb.1, Or.inl hb.2⟩

private theorem extraLeaves_len_nonAscii :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      (e.2.2.length = 32 ∨ e.2.2.length = 64) ∧ ∃ c ∈ e.2.2, 128 ≤ c.toNat := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

private theorem pk39_props :
    (∀ p ∈ pk39Bytes, p.length = 32 ∧ (∃ c ∈ p, 128 ≤ c.toNat) ∧ ∀ b ∈ concrete39Lit, b ≠ p) ∧
    (∀ i < 6, ∀ j < 6, pk39Bytes[i]! = pk39Bytes[j]! → i = j) := by
  have h := cert_pk39_uniq
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  refine ⟨fun p hp => ⟨(h.1 p hp).1.1, (h.1 p hp).1.2, (h.1 p hp).2⟩, fun i hi j hj heq => ?_⟩
  rcases h.2 i hi j hj with rfl | hne
  · rfl
  · exact absurd heq hne

private theorem bytesDisj39_of_len_ne {b : HwBytes} (h : b.length ≠ 32 ∧ b.length ≠ 64) :
    BytesDisj39 b := by
  refine ⟨fun e he heq => ?_, fun hpk => h.1 (pk39_props.1 b hpk).1⟩
  rcases (extraLeaves_len_nonAscii e he).1 with h1 | h1 <;> rw [heq] at h1
  · exact h.1 h1
  · exact h.2 h1

private theorem p39_of_lt32 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (t sh : DY.Bytes) (b : HwBytes) (h : b.length < 32) :
    P39 interp' S0 g0 (t, sh, b) :=
  p39_of_bytesDisj39 (bytesDisj39_of_len_ne ⟨by omega, by omega⟩)

private theorem bytesDisj39_of_allAscii {b : HwBytes} (ha : AllAscii b) : BytesDisj39 b := by
  refine ⟨fun e he heq => ?_, fun hpk => ?_⟩
  · obtain ⟨c, hc, hge⟩ := (extraLeaves_len_nonAscii e he).2; rw [heq] at hc; have := ha c hc; omega
  · obtain ⟨c, hc, hge⟩ := (pk39_props.1 b hpk).2.1; have := ha c hc; omega

private theorem bytesDisj39_of_mem {b : HwBytes} (hm : b ∈ concrete39Lit) : BytesDisj39 b := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact ⟨fun e he => h.1.1.1.1.2 e he b (List.mem_append_right _ hm),
    fun hpk => (pk39_props.1 b hpk).2.2 b hm rfl⟩

private theorem pkExtraDisj39_of_mem {b : HwBytes} (hm : b ∈ pk39Bytes) :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ b := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact fun e he => h.1.1.1.1.2 e he b (List.mem_append_left _ hm)

private theorem allAscii_append {a b : HwBytes} (ha : AllAscii a) (hb : AllAscii b) :
    AllAscii (a ++ b) := fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

private theorem memoDisj39_dhPk {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} (hReal : RealPrimsMatch interp') {sk : DY.Bytes}
    (hsk_mem : sk ∈ n39DhKeys) (hlen : (gamma interp' S0 g0 sk).length = 32)
    (hsk : MemoDisj39 interp' S0 g0 sk)
    (hroot : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ x25519PubBytesFast (gamma interp' S0 g0 sk)) :
    MemoDisj39 interp' S0 g0 (dhPk sk) :=
  memoAll_dhPk hReal hlen hsk
    ⟨hroot, Or.inr ⟨sk, hsk_mem, (gamma_dhPk_real S0 g0 hReal hlen).symm,
      by rw [gamma'_dhPk_real S0 g0 hReal hlen]; rfl⟩⟩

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
    AllAscii (shiftUtf8HwBytes "alice") ∧ AllAscii (shiftUtf8HwBytes "bob") ∧
    AllAscii pqxdhLabelBytes ∧ AllAscii whisperRatchetBytes ∧
    AllAscii localWhisperMessageKeysBytes ∧ AllAscii zeroSaltBytes ∧
    AllAscii spqrA2BBytes ∧ AllAscii spqrB2ABytes ∧ AllAscii spqrIdx1Bytes := by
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
    (lit_wire1.length == 135) && ((aesCbcEncryptFast lit_tg40_ck lit_tg40_iv c1PtFast).length == 16) && (mac1_23209.length == 8) &&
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
        ciphertext := ct3Fast_n39 } pq3Fast_n39 = wire3Fast_n39 := eq_of_beq (by rfl_kernel)

private theorem eq_body3Fast_n39 : wire3Fast_n39 ++ mac3Fast_n39 = body3Fast_n39 := eq_of_beq (by rfl_kernel)

private theorem assumedInjective_concat (a b : DY.Bytes) : assumedInjective (DY.Concat.concat a b) = false := by
  change assumedInjective ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack = false
  unfold assumedInjective; simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_false]

private theorem assumedInjective_trWireMsg (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    assumedInjective (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) = false := by
  unfold assumedInjective
  dsimp only [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg, DY.TrWire.instCanTrWireMsgBytes]
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

private theorem assumedInjective_litOf (bs : HwBytes) : assumedInjective (litOf bs) = false := by
  change assumedInjective ({ lit := ByteArray.mk (bs.map UInt8.ofBitVec).toArray } : DY.Literal.Literal.SubF DY.Bytes).pack = false
  unfold assumedInjective; simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_false]

private theorem serialize_pqxdh_memo_n39 (interp' : ExternInterpretation)
    (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsk_m : MemoDisj39 interp' S0 g0 ls.state.sk)
    (hsk_anc : gamma interp' S0 g0 ls.state.sk ∈ anchor39Keys) :
    MemoDisj39 interp' S0 g0 (DY.Comparse.serialize ls) := by
  have hcert := cert_extra39; unfold checkExtra39Bool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  refine memoAll_serialize_pqxdh ls p39_of_lt32 ?_ hsk_m fun _ _ _ hsuf => ?_
  · apply p39_of_bytesDisj39; apply bytesDisj39_of_allAscii
    rw [ofByteArray_toUTF8_eq_shift]
    rcases hpart with h | h <;> rw [h]
    · exact allAscii_utf8_const.1
    · exact allAscii_utf8_const.2.1
  · refine ⟨fun e he heq => not_isInfix_of_bool (eq_false_of_not_eq_true
        (hcert.1.1.1.2 e he _ hsk_anc)) (by rw [heq]; exact hsuf.isInfix),
      Or.inl fun hpk => not_isInfix_of_bool (eq_false_of_not_eq_true
        ((hcert.2 _ (List.mem_append_left _ hpk)).1.1.2 _ hsk_anc)) hsuf.isInfix⟩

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
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, hr38⟩ := gamma_gClean23209_rands interp' S0
  obtain ⟨hpk0, hpk5, hpk10, hpk22, hpk24, hpk38⟩ := gamma_gClean23209_pks S0 hReal
  obtain ⟨hct0, hrk0, hck0, hpqr0⟩ := gamma_gClean23209_o1 hc0 hReal hkpk
  obtain ⟨hkey0, _, _, _, hstA0_rk, hstA0_cks, hstA1_cks, hct1, hwire1, hmac1, _⟩ :=
    gamma_gClean23209_enc1 hc0 hReal hSpqr hkpk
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
  have hlb1 : gamma interp' S0 gClean23209 (litByte 1) = [0x01#8] := gamma_litByte_eq _ _ _ 1
  have hlb2 : gamma interp' S0 gClean23209 (litByte 2) = [0x02#8] := gamma_litByte_eq _ _ _ 2
  have hlb3 : gamma interp' S0 gClean23209 (litByte 3) = [0x03#8] := gamma_litByte_eq _ _ _ 3
  have hlb5 : gamma interp' S0 gClean23209 (litByte 5) = [0x05#8] := gamma_litByte_eq _ _ _ 5
  have mkP : ∀ {t sh b}, BytesDisj39 b → P39 interp' S0 gClean23209 (t, sh, b) := fun h => p39_of_bytesDisj39 h
  have mkMem : ∀ {t sh b}, b ∈ concrete39Lit → P39 interp' S0 gClean23209 (t, sh, b) := fun h => mkP (bytesDisj39_of_mem h)
  have mkLen : ∀ {t sh b}, b.length ≠ 32 ∧ b.length ≠ 64 → P39 interp' S0 gClean23209 (t, sh, b) := fun h => mkP (bytesDisj39_of_len_ne h)
  have mLb : ∀ b : UInt8, MemoDisj39 interp' S0 gClean23209 (litByte b) := fun b =>
    memoAll_lit _ (p39_of_lt32 _ _ _ (by simp [ofByteArray]))
  have hLitStr_g : ∀ s, gamma interp' S0 gClean23209 (lit s) = shiftUtf8HwBytes s := fun s => by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]
  have mLitStr : ∀ s, AllAscii (shiftUtf8HwBytes s) → MemoDisj39 interp' S0 gClean23209 (lit s) :=
    fun s hs => memoAll_lit _ (mkP (bytesDisj39_of_allAscii (by rw [ofByteArray_toUTF8_eq_shift]; exact hs)))
  have hAsciiByte : ∀ (b : BitVec 8), b.toNat < 128 → AllAscii [b] := fun _ hb c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact hb
  have h38_fast : gamma interp' S0 gClean23209 (tRnd 38 32) = dhsBFast_23209 := hr38.trans rngMsg39_eq_dhsBFast
  -- Leaf `MemoDisj39` facts
  have mRandMem : ∀ {ts sz b}, sz ≠ 0 → gamma interp' S0 gClean23209 (tRnd ts sz) = b → b ∈ concrete39Lit →
      MemoDisj39 interp' S0 gClean23209 (tRnd ts sz) := fun hnz hg hm =>
    memoAll_rand hnz (by
      rw [← gamma_randTerm_nz interp' S0 gClean23209 hnz]
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (tRnd _ _))
      rw [hg]; exact mkMem hm)
  have m0 : MemoDisj39 interp' S0 gClean23209 (tRnd 0 32) := mRandMem (by decide) hr0 (by simp [concrete39Lit])
  have m5 : MemoDisj39 interp' S0 gClean23209 (tRnd 5 32) := mRandMem (by decide) hr5 (by simp [concrete39Lit])
  have m10 : MemoDisj39 interp' S0 gClean23209 (tRnd 10 32) := mRandMem (by decide) hr10 (by simp [concrete39Lit])
  have m16 : MemoDisj39 interp' S0 gClean23209 (tRnd 16 64) := mRandMem (by decide) hr16 (by simp [concrete39Lit])
  have m22 : MemoDisj39 interp' S0 gClean23209 (tRnd 22 32) := mRandMem (by decide) hr22 (by simp [concrete39Lit])
  have m23 : MemoDisj39 interp' S0 gClean23209 (tRnd 23 32) := mRandMem (by decide) hr23 (by simp [concrete39Lit])
  have m24 : MemoDisj39 interp' S0 gClean23209 (tRnd 24 32) := mRandMem (by decide) hr24 (by simp [concrete39Lit])
  have m31 : MemoDisj39 interp' S0 gClean23209 (tRnd 31 32) :=
    memoAll_rand (by decide) (by
      rw [← gamma_randTerm_nz interp' S0 gClean23209 (by decide)]
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (tRnd 31 32))
      rw [hr31]; exact mkLen ⟨by omega, by omega⟩)
  have m32 : MemoDisj39 interp' S0 gClean23209 (tRnd 32 64) := mRandMem (by decide) hr32 (by simp [concrete39Lit])
  have m38 : MemoDisj39 interp' S0 gClean23209 (tRnd 38 32) := mRandMem (by decide) h38_fast (by simp [concrete39Lit])
  -- Public keys `MemoDisj39`
  have mPk0 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 0 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr0.symm ▸ hl0) m0
      (by rw [hr0]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ikAPub_23209; rw [eq_ikAPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  have mPk5 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 5 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr5.symm ▸ hl5) m5
      (by rw [hr5]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ikBPub_23209; rw [eq_ikBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  have mPk10 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 10 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr10.symm ▸ hl10) m10
      (by rw [hr10]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ spkBPub_23209; rw [eq_spkBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  have mPk22 : MemoDisj39 interp' S0 gClean23209 o1Pure.ek :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr22.symm ▸ hl22) m22
      (by rw [hr22]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ ekAPub_23209; rw [eq_ekPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  have mPk24 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 24 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr24.symm ▸ hl24) m24
      (by rw [hr24]; change ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ dhsAPub_23209; rw [eq_dhsAPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  have mPk38 : MemoDisj39 interp' S0 gClean23209 (dhPk (tRnd 38 32)) :=
    memoDisj39_dhPk hReal (by simp [n39DhKeys]) (hr38.symm ▸ hl38) m38
      (by rw [h38_fast, eq_dhsBPk]; exact pkExtraDisj39_of_mem (by simp [pk39Bytes]))
  -- KEM encap (`o1Pure.ct`) and KEM SS
  have hpk16 : gamma interp' S0 gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) = compKyberPk := by
    unfold gamma; rw [gamma'_kemPk]; change S0.kemPk (gamma interp' S0 gClean23209 (tRnd 16 64)) = _; rw [hr16, hkpk]
  have mKemPk := memoAll_kemPk m16
  have mCt0 : MemoDisj39 interp' S0 gClean23209 o1Pure.ct :=
    memoAll_kemEncap_fst (hr23.symm ▸ hl23) mKemPk m23 hct0 (fun _ _ => mkLen ⟨by omega, by omega⟩)
  have hss0_g : gamma interp' S0 gClean23209
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 = compKyberSs0 :=
    Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real.gamma_kemEncap_snd_row0
      S0 gClean23209 hReal hpk16 hr23
  have mSs0 := memoAll_kemEncap_snd (hr23.symm ▸ hl23) mKemPk m23 hss0_g (fun _ _ => mkMem (by simp [concrete39Lit]))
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
  have mDh1 := memoAll_agree_dhPk hc0 hReal (hr0.symm ▸ hl0) (hr10.symm ▸ hl10) m0 m10 mPk0 mPk10
    (fun _ _ => by rw [hr0, hr10]; change P39 _ _ _ (_, _, x25519DhBytesFast hbSetup.aliceId spkBPub_23209)
                   rw [eq_spkBPk, eq_dh1]; exact mkMem (by simp [concrete39Lit]))
  have mDh2 := memoAll_agree_dhPk hc0 hReal (hr22.symm ▸ hl22) (hr5.symm ▸ hl5) m22 m5 mPk22 mPk5
    (fun _ _ => by rw [hr22, hr5]; change P39 _ _ _ (_, _, x25519DhBytesFast rngEkFast ikBPub_23209)
                   rw [eq_ikBPk, eq_dh2]; exact mkMem (by simp [concrete39Lit]))
  have mDh3 := memoAll_agree_dhPk hc0 hReal (hr22.symm ▸ hl22) (hr10.symm ▸ hl10) m22 m10 mPk22 mPk10
    (fun _ _ => by rw [hr22, hr10]; change P39 _ _ _ (_, _, x25519DhBytesFast rngEkFast spkBPub_23209)
                   rw [eq_spkBPk, eq_dh3]; exact mkMem (by simp [concrete39Lit]))
  have mDhInit := memoAll_agree_dhPk hc0 hReal (hr24.symm ▸ hl24) (hr10.symm ▸ hl10) m24 m10 mPk24 mPk10
    (fun _ _ => by rw [hr24, hr10]; change P39 _ _ _ (_, _, x25519DhBytesFast rngDhsFast spkBPub_23209)
                   rw [eq_spkBPk, eq_dhInit]; exact mkMem (by simp [concrete39Lit]))
  have mDhBob := memoAll_agree_dhPk hc0 hReal (hr38.symm ▸ hl38) (hr24.symm ▸ hl24) m38 m24 mPk38 mPk24
    (fun _ _ => by rw [h38_fast, hr24]; change P39 _ _ _ (_, _, x25519DhBytesFast dhsBFast_23209 dhsAPub_23209)
                   rw [eq_dhsAPk, eq_dhBob]; exact mkMem (by simp [concrete39Lit]))
  -- PQXDH IKM & KDF (`o1Pure.keys.{rk, ck, pqr}`)
  have mZero : MemoDisj39 interp' S0 gClean23209 zeroSalt := memoAll_lit _ (mkP (bytesDisj39_of_allAscii hA.2.2.2.2.2.1))
  have mDisc : MemoDisj39 interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity :=
    memoAll_lit _ (by change P39 _ _ _ (_, _, discontinuityBytes); exact mkMem (by simp [concrete39Lit]))
  have hdisc_g : gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes :=
    gamma_literalToBytes_eq _ _ _ _
  have hzero_g : gamma interp' S0 gClean23209 zeroSalt = zeroSaltBytes := gamma_literalToBytes_eq _ _ _ _
  have mIkm3 := memoAll_concat mDh3 mSs0 (by rw [hdh3_g, hss0_g]; exact mkMem (by simp [concrete39Lit]))
  have mIkm2 := memoAll_concat mDh2 mIkm3 (mkLen (by rw [hdh2_g, gamma_concat, hdh3_g, hss0_g]; simp only [List.length_append]; omega))
  have mIkm1 := memoAll_concat mDh1 mIkm2 (mkLen (by rw [hdh1_g, gamma_concat, gamma_concat, hdh2_g, hdh3_g, hss0_g]; simp only [List.length_append]; omega))
  have mIkm := memoAll_concat mDisc mIkm1 (mkLen (by rw [hdisc_g, gamma_concat, gamma_concat, gamma_concat, hdh1_g, hdh2_g, hdh3_g, hss0_g]; simp only [List.length_append]; omega))
  have hpqPrk_g : gamma interp' S0 gClean23209
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2)) = lit_pqPrk := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    rw [gamma_hmac_real S0 gClean23209 hReal, hzero_g, gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hdisc_g, hdh1_g, hdh2_g, hdh3_g, hss0_g, eq_pqPrk]
  have mPqPrk : MemoDisj39 interp' S0 gClean23209
      (hmac zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2)) := by
    unfold hmac DY.Libsignal.PQXDH.pqxdhIkm
    refine memoAll_kdf hReal mZero mIkm ?_
    rw [hzero_g, gamma_concat, gamma_concat, gamma_concat, gamma_concat, hdisc_g, hdh1_g, hdh2_g, hdh3_g, hss0_g, eq_pqPrk]
    exact mkMem (by simp [concrete39Lit])
  have mPqLbl := mLitStr _ hA.2.2.1
  have hpqLbl_g : gamma interp' S0 gClean23209 DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLabelBytes := hLitStr_g _
  have mRk0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.rk :=
    memoAll_hkdfBlock1 hReal mPqPrk mPqLbl (mLb 1)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkMem (Eq.mpr (congrArg (· ∈ concrete39Lit)
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g (congrArg (· ++ [1#8]) hpqLbl_g)) eq_keysRk))
        (by simp [concrete39Lit])))
  have mCk0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.ck :=
    memoAll_hkdfBlock2 hReal mPqPrk mRk0 mPqLbl (mLb 2)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (Eq.mpr (congrArg (fun b => b.length ≠ 32 ∧ b.length ≠ 64)
        (congrArg₂ HAppend.hAppend (hrk0.trans eq_rk0_23209) (congrArg (· ++ [2#8]) hpqLbl_g)))
        (by simp only [List.length_append, List.length_singleton]; omega)))
      (fun _ _ => mkMem (Eq.mpr (congrArg (· ∈ concrete39Lit)
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g
          (congrArg₂ HAppend.hAppend (hrk0.trans eq_rk0_23209) (congrArg (· ++ [2#8]) hpqLbl_g)))
          eq_keysCk))
        (by simp [concrete39Lit])))
  have mPqr0 : MemoDisj39 interp' S0 gClean23209 o1Pure.keys.pqr :=
    memoAll_hkdfBlock3 hReal mPqPrk mCk0 mPqLbl (mLb 3)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hpqLbl_g ▸ hA.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (Eq.mpr (congrArg (fun b => b.length ≠ 32 ∧ b.length ≠ 64)
        (congrArg₂ HAppend.hAppend (hck0.trans eq_ck0_23209) (congrArg (· ++ [3#8]) hpqLbl_g)))
        (by simp only [List.length_append, List.length_singleton]; omega)))
      (fun _ _ => mkMem (Eq.mpr (congrArg (· ∈ concrete39Lit)
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g
          (congrArg₂ HAppend.hAppend (hck0.trans eq_ck0_23209) (congrArg (· ++ [3#8]) hpqLbl_g)))
          eq_keysPqr))
        (by simp [concrete39Lit])))
  -- Alice & Bob serialized IKs
  have mSerA : MemoDisj39 interp' S0 gClean23209 stA0Pure.myIk :=
    memoAll_concat (mLb 5) mPk0 (mkLen (by
      rw [show DY.Libsignal.PQXDH.ecKeyType = 5 from rfl, show o1Pure.ikA = dhPk (tRnd 0 32) from rfl,
          hlb5, hpk0, eq_ikAPk]
      simp only [List.length_append, List.length_singleton]; omega))
  have mSerB : MemoDisj39 interp' S0 gClean23209 stA0Pure.peerIk :=
    memoAll_concat (mLb 5) mPk5 (mkLen (by
      rw [show DY.Libsignal.PQXDH.ecKeyType = 5 from rfl, show o1Pure.ikB = dhPk (tRnd 5 32) from rfl,
          hlb5, hpk5, eq_ikBPk]
      simp only [List.length_append, List.length_singleton]; omega))
  have hSerA_g : gamma interp' S0 gClean23209 stA0Pure.myIk = 0x05#8 :: lit_ikAPk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.PQXDH.ecKeyType]
    rw [gamma_concat, hlb5, hpk0, eq_ikAPk]; rfl
  have hSerB_g : gamma interp' S0 gClean23209 stA0Pure.peerIk = 0x05#8 :: lit_ikBPk := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.PQXDH.ecKeyType]
    rw [gamma_concat, hlb5, hpk5, eq_ikBPk]; rfl
  -- `stA0Pure` fields (`rk`, `cks`, `sid`, `spqr`)
  have mWrLbl := mLitStr "WhisperRatchet" hA.2.2.2.1
  have hWrLbl_g : gamma interp' S0 gClean23209 (lit "WhisperRatchet") = whisperRatchetBytes := hLitStr_g "WhisperRatchet"
  have hstA0Prk_g : gamma interp' S0 gClean23209
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32))) = lit_stA0Prk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hrk0, eq_rk0_23209, hdhInit_g, eq_stA0Prk]
  have mStA0Prk : MemoDisj39 interp' S0 gClean23209
      (hmac o1Pure.keys.rk (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32))) := by
    unfold hmac; refine memoAll_kdf hReal mRk0 mDhInit ?_
    rw [hrk0, eq_rk0_23209, hdhInit_g, eq_stA0Prk]; exact mkMem (by simp [concrete39Lit])
  have mStA0Rk : MemoDisj39 interp' S0 gClean23209 stA0Pure.rk :=
    memoAll_hkdfBlock1 hReal mStA0Prk mWrLbl (mLb 1)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => by rw [show o1Pure.spk = dhPk (tRnd 10 32) from rfl, hstA0Prk_g, hWrLbl_g, eq_stA0Rk]
                     exact mkMem (by simp [concrete39Lit]))
  have mStA0Cks : MemoDisj39 interp' S0 gClean23209 stA0Pure.cks :=
    memoAll_hkdfBlock2 hReal mStA0Prk mStA0Rk mWrLbl (mLb 2)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (by rw [show gamma _ _ _ (hkdfBlock1 _ _) = rkA0_23209 from hstA0_rk, eq_rkA0_23209, hWrLbl_g]
                            simp only [List.length_append, List.length_singleton]; omega))
      (fun _ _ => by rw [show gamma _ _ _ (hkdfBlock1 _ _) = rkA0_23209 from hstA0_rk,
                         show o1Pure.spk = dhPk (tRnd 10 32) from rfl, hstA0Prk_g, eq_rkA0_23209, hWrLbl_g, eq_stA0Cks]
                     exact mkMem (by simp [concrete39Lit]))
  have mStA0Sid : MemoDisj39 interp' S0 gClean23209 stA0Pure.sid :=
    memoAll_concat mPk24 mRk0 (by rw [hpk24, eq_dhsAPk, hrk0, eq_rk0_23209]; exact mkMem (by simp [concrete39Lit]))
  have mSpqrA2B : MemoDisj39 interp' S0 gClean23209 spqrA2B := memoAll_lit _ (mkP (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.1))
  have mSpqrB2A : MemoDisj39 interp' S0 gClean23209 spqrB2A := memoAll_lit _ (mkP (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.2.1))
  have mSpqrIdx1 : MemoDisj39 interp' S0 gClean23209 (DY.Spqr.encodeSpqrIndexTerm 1) :=
    memoAll_lit _ (mkP (bytesDisj39_of_allAscii hA.2.2.2.2.2.2.2.2))
  have mSpqrA0 : MemoDisj39 interp' S0 gClean23209 stA0Pure.spqr := memoAll_spqrInit mPqr0 mSpqrA2B
  have mKey0 : MemoDisj39 interp' S0 gClean23209 key0Pure := memoAll_spqrChainKey mPqr0 mSpqrA2B mSpqrIdx1
  have mPqMsg1 : MemoDisj39 interp' S0 gClean23209 (pqMsg1Pure 64) := memoAll_spqrSendMsg mSpqrA0 m32
  have mSpqrA1 : MemoDisj39 interp' S0 gClean23209 (stA1Pure 64).spqr := memoAll_spqrSendState mSpqrA0 m32
  have mSpqrB1 : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).spqr := memoAll_spqrRecvState (memoAll_spqrInit mPqr0 mSpqrB2A) mPqMsg1
  -- `stA1Pure.cks`, `seed1`, `trMsgKeys`, `encMsg1Pure`
  have mStA1Cks : MemoDisj39 interp' S0 gClean23209 (stA1Pure 64).cks := by
    dsimp only [stA1Pure, encSt, kdfCk, hmac]
    refine memoAll_kdf hReal mStA0Cks (mLb 2) ?_
    rw [hstA0_cks, eq_cksA0_23209, hlb2, eq_stA1Cks]; exact mkMem (by simp [concrete39Lit])
  have hseed1_g : gamma interp' S0 gClean23209 (kdfCk stA0Pure.cks).2 = lit_seed1 := by
    dsimp only [kdfCk]; rw [gamma_hmac_real S0 gClean23209 hReal, hstA0_cks, eq_cksA0_23209, hlb1, eq_seed1]
  have mSeed1 : MemoDisj39 interp' S0 gClean23209 (kdfCk stA0Pure.cks).2 := by
    dsimp only [kdfCk, hmac]; refine memoAll_kdf hReal mStA0Cks (mLb 1) ?_
    rw [hstA0_cks, eq_cksA0_23209, hlb1, eq_seed1]; exact mkMem (by simp [concrete39Lit])
  have mWmkLbl := mLitStr "WhisperMessageKeys" hA.2.2.2.2.1
  have hWmkLbl_g : gamma interp' S0 gClean23209 (lit "WhisperMessageKeys") = localWhisperMessageKeysBytes := hLitStr_g _
  have htg40_prk_g : gamma interp' S0 gClean23209 (hmac key0Pure (kdfCk stA0Pure.cks).2) = lit_tg40_prk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hkey0, eq_salt1, hseed1_g, eq_tg40_prk]
  have mTg40Prk : MemoDisj39 interp' S0 gClean23209 (hmac key0Pure (kdfCk stA0Pure.cks).2) := by
    unfold hmac; refine memoAll_kdf hReal mKey0 mSeed1 ?_
    rw [hkey0, eq_salt1, hseed1_g, eq_tg40_prk]; exact mkMem (by simp [concrete39Lit])
  have htg40_ck_g : gamma interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey = lit_tg40_ck := by
    dsimp only [trMsgKeys, hkdfBlock1]; rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, hWmkLbl_g, hlb1, eq_tg40_ck]
  have mTg40Ck : MemoDisj39 interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey :=
    memoAll_hkdfBlock1 hReal mTg40Prk mWmkLbl (mLb 1)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => by rw [htg40_prk_g, hWmkLbl_g, eq_tg40_ck]; exact mkMem (by simp [concrete39Lit]))
  have htg40_mk_g : gamma interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey = lit_tg40_mk := by
    dsimp only [trMsgKeys, hkdfBlock2]
    rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 (hkdfBlock1 _ _) = lit_tg40_ck from htg40_ck_g, hWmkLbl_g, hlb2, eq_tg40_mk]
  have mTg40Mk : MemoDisj39 interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey :=
    memoAll_hkdfBlock2 hReal mTg40Prk mTg40Ck mWmkLbl (mLb 2)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (by rw [show gamma _ _ _ (hkdfBlock1 _ _) = lit_tg40_ck from htg40_ck_g, hWmkLbl_g]
                            simp only [List.length_append, List.length_singleton]; omega))
      (fun _ _ => by rw [htg40_prk_g, show gamma _ _ _ (hkdfBlock1 _ _) = lit_tg40_ck from htg40_ck_g, hWmkLbl_g, eq_tg40_mk]
                     exact mkMem (by simp [concrete39Lit]))
  have htg40_iv_g : gamma interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv = lit_tg40_iv := by
    dsimp only [trMsgKeys, hkdfBlock3]
    rw [gamma_hmac_real S0 gClean23209 hReal, htg40_prk_g, gamma_concat, gamma_concat,
        show gamma interp' S0 gClean23209 (hkdfBlock2 _ _) = lit_tg40_mk from htg40_mk_g, hWmkLbl_g, hlb3, eq_tg40_iv]
  have mTg40Iv : MemoDisj39 interp' S0 gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv :=
    memoAll_hkdfBlock3 hReal mTg40Prk mTg40Mk mWmkLbl (mLb 3)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWmkLbl_g ▸ hA.2.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (by rw [show gamma _ _ _ (hkdfBlock2 _ _) = lit_tg40_mk from htg40_mk_g, hWmkLbl_g]
                            simp only [List.length_append, List.length_singleton]; omega))
      (fun _ _ => by rw [htg40_prk_g, show gamma _ _ _ (hkdfBlock2 _ _) = lit_tg40_mk from htg40_mk_g, hWmkLbl_g, eq_tg40_iv]
                     exact mkMem (by simp [concrete39Lit]))
  have mCt1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.ciphertext := by
    dsimp only [encSig1Pure, encSig]
    refine memoAll_symEnc hReal (htg40_ck_g.symm ▸ hl_tg40_ck) (by rw [htg40_iv_g, hl_tg40_iv]; omega)
      mTg40Ck mTg40Iv m31 fun _ _ => ?_
    rw [htg40_ck_g, htg40_iv_g, hr31]
    exact mkLen ⟨by omega, by omega⟩
  have mWire1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.wire :=
    memoAll_trWireMsg _ _ _ _ _ _ _ mPk24 mCt1 mPqMsg1 fun _ _ => by
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire)
      rw [hwire1, eq_wire1]; exact mkLen ⟨by omega, by omega⟩
  have mMac1 : MemoDisj39 interp' S0 gClean23209 (encSig1Pure 64).2.mac := by
    change MemoDisj39 interp' S0 gClean23209 (computeMac (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire)
    unfold computeMac hmac
    refine memoAll_trunc8 (memoAll_kdf hReal mTg40Mk
      (memoAll_concat mSerA
        (memoAll_concat mSerB mWire1 (mkLen (by rw [hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)))
        (mkLen (by rw [hSerA_g, gamma_concat, hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)))
      (by rw [htg40_mk_g, gamma_concat, gamma_concat, hSerA_g, hSerB_g, hwire1, eq_wire1, eq_tg40_fmac]
          exact mkMem (by simp [concrete39Lit])))
      (p39_of_lt32 _ _ _ (by simp [List.length_take]))
  have mEncMsg1 : MemoDisj39 interp' S0 gClean23209 (encMsg1Pure 64) :=
    memoAll_concat mWire1 mMac1 (mkLen (by
      change (gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire ++
              gamma interp' S0 gClean23209 (encSig1Pure 64).2.mac).length ≠ 32 ∧
             (gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire ++
              gamma interp' S0 gClean23209 (encSig1Pure 64).2.mac).length ≠ 64
      rw [hwire1, eq_wire1, hmac1]; simp only [List.length_append]; omega))
  -- `stB1Pure 64` fields
  have hstBPrk_g : gamma interp' S0 gClean23209 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) = lit_stBPrk := by
    rw [gamma_hmac_real S0 gClean23209 hReal, hstA0_rk, eq_rkA0_23209, hdhBob_g, eq_stBPrk]
  have mStBPrk : MemoDisj39 interp' S0 gClean23209 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) := by
    unfold hmac; refine memoAll_kdf hReal mStA0Rk mDhBob ?_
    rw [hstA0_rk, eq_rkA0_23209, hdhBob_g, eq_stBPrk]; exact mkMem (by simp [concrete39Lit])
  have hstB1Rk_eq : (stB1Pure 64).rk = hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) (lit "WhisperRatchet") := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
  have hstB1Cks_eq : (stB1Pure 64).cks = hkdfBlock2 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32))) (lit "WhisperRatchet") := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl
  have hstB1Rk_g : gamma interp' S0 gClean23209 (stB1Pure 64).rk = lit_rkB1 := by
    rw [hstB1Rk_eq]; unfold hkdfBlock1; rw [gamma_hmac_real S0 gClean23209 hReal, hstBPrk_g, gamma_concat, hWrLbl_g, hlb1, eq_rkB1]
  have mStB1Rk : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).rk := by
    rw [hstB1Rk_eq]
    exact memoAll_hkdfBlock1 hReal mStBPrk mWrLbl (mLb 1)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => by rw [hstBPrk_g, hWrLbl_g, eq_rkB1]; exact mkMem (by simp [concrete39Lit]))
  have mStB1Cks : MemoDisj39 interp' S0 gClean23209 (stB1Pure 64).cks := by
    rw [hstB1Cks_eq]
    exact memoAll_hkdfBlock2 hReal mStBPrk (hstB1Rk_eq ▸ mStB1Rk) mWrLbl (mLb 2)
      (fun _ _ => mkP (bytesDisj39_of_allAscii (allAscii_append (hWrLbl_g ▸ hA.2.2.2.1) (hAsciiByte _ (by decide)))))
      (fun _ _ => mkLen (by rw [← hstB1Rk_eq, hstB1Rk_g, hWrLbl_g]; simp only [List.length_append, List.length_singleton]; omega))
      (fun _ _ => by rw [hstBPrk_g, ← hstB1Rk_eq, hstB1Rk_g, hWrLbl_g, eq_cksB1]; exact mkMem (by simp [concrete39Lit]))
  have hstB1Sid_eq : (stB1Pure 64).sid = stA0Pure.sid := by
    dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0, stA0Pure, aliceSt, encSig]; rw [x25519Key_dhPk_eq]
  -- `tMut3_23209` memo classification
  have hwMut_g : gamma interp' S0 gClean23209 wMut3_23209 = wire3Fast_n39 := by
    unfold wMut3_23209 gamma; rw [gamma'_trWireMsg]; dsimp only [node]
    have ha0 : gClean23209.addr (DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
        (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation) = [] := by
      dsimp only [gClean23209]
      rw [Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real.isVer4Wire_trWireMsg]; rfl
    change DY.Libsignal.Composed.Refinement.trWireBytes (gClean23209.addr _) _
      { version := 0, ratchetKey := gamma interp' S0 gClean23209 (dhPk (tRnd 24 32)), counter := 1, previousCounter := 0,
        ciphertext := gamma interp' S0 gClean23209 (litOf ct3Fast_n39) } (gamma interp' S0 gClean23209 (litOf pq3Fast_n39)) = wire3Fast_n39
    rw [ha0, hpk24, eq_dhsAPk, show gamma interp' S0 gClean23209 (litOf ct3Fast_n39) = ct3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl,
        show gamma interp' S0 gClean23209 (litOf pq3Fast_n39) = pq3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl]
    exact eq_wire3Fast_n39
  have mMut3_and_inj : ∀ y ∈ (gamma' interp' S0 gClean23209 tMut3_23209).memo,
      P39 interp' S0 gClean23209 y ∧ (assumedInjective y.1 = true → y.2.2 ∈ inj39Bytes) := by
    intro y hy; unfold tMut3_23209 at hy; rw [gamma'_concat] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with hy0 | hw | hm
    · rw [hy0]
      refine ⟨?_, fun hai => by rw [assumedInjective_concat] at hai; cases hai⟩
      have hbody : gamma interp' S0 gClean23209 wMut3_23209 ++ gamma interp' S0 gClean23209 (litOf mac3Fast_n39) = body3Fast_n39 := by
        rw [hwMut_g, show gamma interp' S0 gClean23209 (litOf mac3Fast_n39) = mac3Fast_n39 from by unfold gamma; rw [gamma'_litOf]; rfl]
        exact eq_body3Fast_n39
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 wMut3_23209 ++ gamma interp' S0 gClean23209 (litOf mac3Fast_n39))
      rw [hbody]; exact mkLen ⟨by omega, by omega⟩
    · unfold wMut3_23209 at hw; rw [gamma'_trWireMsg] at hw
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hw
      rcases hw with hw0 | hrk | hct | hpq
      · rw [hw0]; refine ⟨?_, fun hai => by rw [assumedInjective_trWireMsg] at hai; cases hai⟩
        have hb' : (gamma' interp' S0 gClean23209 wMut3_23209).bytes = wire3Fast_n39 := hwMut_g
        unfold wMut3_23209 at hb'; rw [gamma'_trWireMsg] at hb'; dsimp only [node] at hb'
        change P39 _ _ _ (_, _, DY.Libsignal.Composed.Refinement.trWireBytes _ _ _ _)
        rw [hb']; exact mkLen ⟨by omega, by omega⟩
      · refine ⟨mPk24 y hrk, fun _ => ?_⟩
        rw [gamma'_dhPk_real S0 gClean23209 hReal (hr24.symm ▸ hl24)] at hrk
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hrk
        rcases hrk with rfl | h24'
        · change x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 24 32)) ∈ inj39Bytes
          rw [hr24]; change dhsAPub_23209 ∈ inj39Bytes; rw [eq_dhsAPk]; simp [inj39Bytes, pk39Bytes]
        · change y ∈ (gamma' interp' S0 gClean23209 (randTerm 24 32)).memo at h24'
          rw [gamma'_randTerm_nz interp' S0 gClean23209 (by decide)] at h24'
          simp only [node, List.flatMap_nil, List.mem_singleton] at h24'; subst h24'
          change gClean23209.σ 24 32 ∈ inj39Bytes
          rw [← gamma_randTerm_nz interp' S0 gClean23209 (by decide), show randTerm 24 32 = tRnd 24 32 from rfl, hr24]
          simp [inj39Bytes]
      · rw [gamma'_litOf] at hct; simp only [node, List.flatMap_nil, List.mem_singleton] at hct; subst hct
        exact ⟨mkLen ⟨by omega, by omega⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
      · rw [gamma'_litOf] at hpq; simp only [node, List.flatMap_nil, List.mem_singleton] at hpq; subst hpq
        exact ⟨mkLen ⟨by omega, by omega⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
    · rw [gamma'_litOf] at hm; simp only [node, List.flatMap_nil, List.mem_singleton] at hm; subst hm
      exact ⟨mkLen ⟨by omega, by omega⟩, fun hai => by rw [assumedInjective_litOf] at hai; cases hai⟩
  -- Proxy roots of storedStates
  have mStRoots : ∀ ls ∈ storedStates r0 (t9Clean 64),
      (∀ p ∈ trStateProxyRoots ls, MemoDisj39 interp' S0 gClean23209 p) ∧
      gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ∈ anchor39Keys := by
    rw [storedStates_t9Clean ha hb hopk]
    have hancA : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 o1Pure.keys.ck ∈ anchor39Keys; rw [hck0, eq_ck0_23209]; simp [anchor39Keys]
    have hancB : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"bob", stB1Pure 64⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 (cB'Pure 64).chainKey ∈ anchor39Keys; rw [cB'Pure_chainKey_eq, hstA1_cks, eq_cksA1_23209]; simp [anchor39Keys]
    have hStrP : ∀ s, s = "alice" ∨ s = "bob" →
        P39 interp' S0 gClean23209 (DY.Literal.literalToBytes s.toUTF8, DY.Literal.literalToBytes s.toUTF8, ofByteArray s.toUTF8) := by
      intro s hs; apply mkP; apply bytesDisj39_of_allAscii; rw [ofByteArray_toUTF8_eq_shift]
      rcases hs with rfl | rfl
      · exact hA.1
      · exact hA.2.1
    have hProxyHelper : ∀ (ls : DY.PersistentLocalState.LocalState TRState),
        (ls.participant = "alice" ∨ ls.participant = "bob") →
        (ls.state.peer = "alice" ∨ ls.state.peer = "bob") →
        (∀ c ∈ ls.state.recv, c.rIdx < 20) →
        (∀ t ∈ [ls.state.myIk, ls.state.peerIk, ls.state.rk, ls.state.dhs, ls.state.cks,
            ls.state.sid, ls.state.spqr] ++ ls.state.recv.flatMap (fun c => [c.ratchetKey, c.chainKey]),
          MemoDisj39 interp' S0 gClean23209 t) →
        ∀ p ∈ trStateProxyRoots ls, MemoDisj39 interp' S0 gClean23209 p := by
      intro ls hp1 hp2 hrc hcore p hp
      have hancM : MemoDisj39 interp' S0 gClean23209 (stateAnchorPair ls).1 ∧
          MemoDisj39 interp' S0 gClean23209 (stateAnchorPair ls).2 := by
        unfold stateAnchorPair
        cases hgl : ls.state.recv.getLast? with
        | none => exact ⟨hcore _ (by simp), memoAll_lit .empty (p39_of_lt32 _ _ _ (by simp [ofByteArray]))⟩
        | some cLast =>
          have hc := List.mem_of_getLast? hgl
          exact ⟨hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hc, by simp⟩)),
            memoAll_recvTailTerm p39_of_lt32 cLast (hrc cLast hc)⟩
      unfold trStateProxyRoots at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
      rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact (memoAll_bool_serialize p39_of_lt32 true h).1
      · exact (memoAll_bool_serialize p39_of_lt32 false h).1
      · exact memoAll_slowString_serialize p39_of_lt32 _ (hStrP _ hp1) h
      · exact memoAll_slowString_serialize p39_of_lt32 _ (hStrP _ hp2) h
      · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact (memoAll_uint32_serialize p39_of_lt32 _ h).1
      · exact (memoAll_uint32_serialize p39_of_lt32 _ h).1
      · subst h; exact hcore _ (by simp)
      · exact (memoAll_slowNat_serialize p39_of_lt32 _ h).1
      · rcases h with rfl | rfl | rfl | rfl
        · exact hcore _ (by simp)
        · exact memoAll_lit .empty (p39_of_lt32 _ _ _ (by simp [ofByteArray]))
        · exact hancM.1
        · exact hancM.2
      · obtain ⟨c, hc, hcm⟩ := h
        rcases hcm with ((rfl | rfl) | h1) | h2
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))
        · exact (memoAll_uint32_serialize p39_of_lt32 _ h1).1
        · exact (memoAll_slowNat_serialize p39_of_lt32 _ h2).1
    intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · refine ⟨hProxyHelper _ (Or.inl rfl) (Or.inr rfl)
        (fun c hc => by simp [stA0Pure, aliceSt] at hc; subst hc; decide) ?_, hancA⟩
      intro t ht; simp only [stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      all_goals first | exact mSerA | exact mSerB | exact mStA0Rk | exact m24 | exact mStA0Cks | exact mStA0Sid | exact mSpqrA0 | exact mPk10 | exact mCk0
    · refine ⟨hProxyHelper _ (Or.inl rfl) (Or.inr rfl)
        (fun c hc => by simp [stA1Pure, encSt, stA0Pure, aliceSt] at hc; subst hc; decide) ?_, hancA⟩
      intro t ht; simp only [stA1Pure, encSt, stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      all_goals first | exact mSerA | exact mSerB | exact mStA0Rk | exact m24 | exact mStA1Cks | exact mStA0Sid | exact mSpqrA1 | exact mPk10 | exact mCk0
    · refine ⟨hProxyHelper _ (Or.inr rfl) (Or.inl rfl)
        (fun c hc => by simp [stB1Pure, cB'Pure] at hc; subst hc; decide) ?_, hancB⟩
      intro t ht; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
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
  have hcert := cert_extra39; unfold checkExtra39Bool at hcert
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
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | ((try rw [hpk0, eq_ikAPk] at hgam)
         (try rw [hpk5, eq_ikBPk] at hgam)
         (try rw [hpk10, eq_spkBPk] at hgam)
         (try rw [hpk22', eq_ekPk] at hgam)
         (try rw [hpk24, eq_dhsAPk] at hgam)
         (try rw [hPk38_lit] at hgam)
         exact absurd (congrArg List.head? hgam) (by decide))
  have hAllMemo : ∀ y ∈ (prefixTerms r0 (t9Clean 64) (visClean5 64) ++ [tMut3_23209]).flatMap
        (fun t => (gamma' interp' S0 gClean23209 t).memo), P39 interp' S0 gClean23209 y := by
    intro y hy; rw [List.flatMap_append] at hy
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
        · exact ⟨fun e he heq => not_isSuffix_of_not_isInfix (not_isInfix_of_bool
              (eq_false_of_not_eq_true (hExAnc e he _ (mStRoots ls hls).2))) (heq ▸ hsuf),
            Or.inl fun hpk => not_isSuffix_of_not_isInfix (not_isInfix_of_bool
              (eq_false_of_not_eq_true ((hInjEx y.2.2 (List.mem_append_left _ hpk)).1.1.2 _ (mStRoots ls hls).2))) hsuf⟩
      · simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hsec
        rcases hsec with rfl | rfl | rfl | rfl
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inl rfl) m0 (by change gamma _ _ _ (tRnd 0 32) ∈ _; rw [hr0]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m5 (by change gamma _ _ _ (tRnd 5 32) ∈ _; rw [hr5]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m10 (by change gamma _ _ _ (tRnd 10 32) ∈ _; rw [hr10]; simp [anchor39Keys]) y hmy
        · exact serialize_pqxdh_memo_n39 interp' S0 gClean23209 _ (Or.inr rfl) m16 (by change gamma _ _ _ (tRnd 16 64) ∈ _; rw [hr16]; simp [anchor39Keys]) y hmy
      · simp only [List.mem_singleton] at hpt; subst hpt; exact m31 y hmy
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy_new
      exact (mMut3_and_inj y hy_new).1
  have hInjDisj : ∀ {b : HwBytes}, b ∈ inj39Bytes →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ (e.2.2 <:+ b)) ∧
      (∀ ls ∈ storedStates r0 (t9Clean 64),
        ¬ ((gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ++
            gamma interp' S0 gClean23209 (stateAnchorPair ls).2) <:+ b)) ∧
      b.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, b ≠ lb) := by
    intro b hb_in; have h1 := hInjEx b hb_in
    refine ⟨fun e he hsub => ?_, fun ls hls => not_isSuffix_of_not_isInfix
        (not_isInfix_of_bool (eq_false_of_not_eq_true (h1.1.1.2 _ (mStRoots ls hls).2))),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    have h2 := eq_false_of_not_eq_true (h1.1.1.1 e he)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2; exact h2 hdrop
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he y hy; exact (hAllMemo y (by rw [List.flatMap_append]; exact hy)).1 e he
  · intro e he ls hls
    exact not_isSuffix_of_not_isInfix (not_isInfix_of_bool (eq_false_of_not_eq_true (hExAnc e he _ (mStRoots ls hls).2)))
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      have hf := eq_false_of_not_eq_true h; rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf
      exact absurd hdrop hf
  · intro e he; exact ⟨bne_iff_ne.mp (hExLit e he).1, fun lb hlb => bne_iff_ne.mp ((hExLit e he).2 lb hlb)⟩
  · intro y hy hinj; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact hInjDisj ((mMut3_and_inj y hy).2 hinj)
  · intro s hs y hy hbytes
    rcases (hAllMemo y hy).2 with hnot | ⟨s', hs', heq_b, heq_sh⟩
    · exact absurd (hbytes ▸ hDhInPk s hs) hnot
    · rw [hDhInj s hs s' hs' (hbytes.trans heq_b), heq_sh]
  · intro s₁ hs₁ s₂ hs₂ hbytes; rw [hDhInj s₁ hs₁ s₂ hs₂ hbytes]
  · intro s hs; exact hInjDisj (List.mem_append_left _ (hDhInPk s hs))

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper
