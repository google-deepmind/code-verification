/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Actions.PersistentLocalState
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Real-Primitive Call-2 Non-Collision Proof (`Memo`) for `natural-05-kem-ciphertext-prefix-slice`

Proves `not_nextEventCollides_ev2_n05_real` on `[.run evInit, .run evSend]` followed by
`evRecv msg38_n05` (`1,570`-byte `kyber_ciphertext` = `0x08 :: (compKyberCt0 ++ [0x42#8])`) under
`CliSetupMatchesRealPinnedN05 setup` and `RealSpqrSemantics S` by extending the shared 38-node
`PreKey3CallSpec` / `Dag38KdfLits` DAG with the implicit-reject key schedule for `ctN05`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo

attribute [local irreducible] Symbolic.BugInjection.hexBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (HandshakeKeys agree errToOption pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState computeMac consumeMessageKey createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 kdfCk lit
   litByte parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup
   OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup Step VisEntry bobTrials ecKey gamma
   gamma' getMessageSentAt_attackerKnows honestSaltsOf kyberDecapsBytes kyberKey lastSent litOf
   node parsePreKeyWire plaintextTerms preKeyRepresentationsOn preKeySpqrIndex randTerm runTrace
   secretBytes setupPublic setupSecret spqrKeyBytes storedSecrets storedStates trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberPk)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encOut encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC (encSalt_iniAliceStartState_eq_spqrChainKey)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (CliSetupMatchesRealPinnedN05 msg38N05Fast msg38_n05 msg38_n05_eq_fast n05DefaultRejKey setup)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean2_23209_real pubBytes_aliceId_23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1 gamma_gClean23209_pks
   gamma_gClean23209_rands ghostAndSemMatchSetup_gClean23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (not_readCollisionCli_ssClean2_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec cert_pSent23209_props ct0_23209 dhsAPub_23209 ekAPub_23209
   hbSetup ikAPub_23209 mac1_23209 parse_sentWireFast pqMsg1_23209 spqrA2BBytes spqrIdx1Bytes
   wire1_23209)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_kemPk gamma'_kemRejKey gamma_concat gamma_litOf_eq hkdfBlock1Fast hkdfBlock2Fast
   hkdfBlock3Fast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers assumedInjective_kemRejKey computeTrMacFast gamma_computeMac_trMsgKeys_real
   listCovers_mono noCandCollisionHsBool not_kyberMismatchOn_of_view_none
   not_macTagForgeryOrCollision_nil not_macTagForgeryOrCollision_of_ne
   not_memoCollisionOn_of_candHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (InDag RealCoins38 adFast adTailFast allDagCands38 anchorSfxs38 anchorSfxs38Of
   anchors_mem_anchorSfxs38 canonicalOut canonicalStA coreSingleCands38 dh1Fast dh2Fast dh3Fast
   dh4Fast encHmacFast ff32Bytes hbAliceId hbBobId hbSpk hkdf123CandsOf hkdf12CandsOf
   inDag_agreeDhPk inDag_concat inDag_core38 inDag_kdf inDag_litBytes inDag_litOf inDag_mono
   inDag_trunc8 listCovers_flatMap_of_forall listCovers_mem_cons listCovers_proxyRoots38
   listCovers_union myIkFast ofByteArray_toUTF8_eq peerIkFast pk0Fast pk10Fast pk5Fast pkDhsFast
   pkEkFast pqxdhLabelBytes proxyRoots38 shapeFn38 termOfTag38 trStateProxyRoots_sub_proxyRoots38
   whisperMsgKeysBytes whisperRatchetBytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean m1Clean_props
   plaintextTerms_visClean2 r0 runTrace_ssClean2 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 spqrHeaded_computeMac ssClean2 storedSecrets_t6Clean storedStates_t6Clean
   t5_sent_25_26 t6Clean visClean2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (encMsg1Pure encSig1Pure o1Pure stA0Pure stA1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq dh1Fast_eq dh1Lit dh2Fast_eq dh2Lit dh3Fast_eq dh3Lit
   dh4Fast_eq dh4Lit pk0Fast_eq pk0Lit pk5Fast_eq pk5Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
  (sentWireInnerLit sentWireInner_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
  (akMkFast_eq encSaltFast_eq encSaltLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (adLit adTailLit allDagCands38_eq anchorSfxs38_eq coreSingleCands38Lit encHmacLit
   tailDagCands38Lit)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (setupPublic_0_bridge setupPublic_2_bridge spqrRecv_spqrInit_spqrB2A_eq_bridge view_pack_none)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_nextEventCollides_accepted_prekey not_preKeyStartCollidesOrRejects_of_clean)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm aliceSt createChain_comm encSig parse_encMsg)

section HexElab
open Lean (Expr mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private meta def mkByteListFromHex (s : String) : Expr := Id.run do
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let arr := s.toByteArray
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi := hexNib (Char.ofNat (arr.get! (2 * revIdx)).toNat)
    let lo := hexNib (Char.ofNat (arr.get! (2 * revIdx + 1)).toNat)
    acc := mkApp3 (mkConst ``List.cons [0]) bv8
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit (16 * hi + lo))) acc
  return acc

end HexElab

local elab "fast_hex " s:str : term => return mkByteListFromHex s.getString

private def lit_ikAPk : HwBytes := fast_hex "5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"
private def lit_ekPk : HwBytes := fast_hex "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"
private def lit_mac1 : HwBytes := fast_hex "e92926fbc7cfaa39"

private theorem eq_ikAPub_lit : ikAPub_23209 = lit_ikAPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekAPub_lit : ekAPub_23209 = lit_ekPk := eq_of_beq (by rfl_kernel)
private theorem eq_mac1_lit : mac1_23209 = lit_mac1 := eq_of_beq (by rfl_kernel)

/-! ## 1. `pN05`, `xN05`, and Membership in `preKeyRepresentationsOn` -/

private theorem setup_clear_eq_hbSetup :
    { setup with kyberCts := [] } = { hbSetup with kyberCts := [] } := rfl

private theorem fits_hbSetup_of_n05 {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinnedN05 setup iw r) :
    CliSetupMatchesRealPinnedSpec hbSetup iw r := by
  refine ⟨⟨?_, hf.1.1.2.1, hf.1.1.2.2⟩, hf.1.2.1, hf.1.2.2⟩
  rw [← setup_clear_eq_hbSetup]
  exact hf.1.1.1

private theorem msg38N05Fast_parses : (parsePreKeyWire msg38N05Fast).isSome = true := by
  rfl_kernel

private def pN05 : PreKeyFields :=
  (parsePreKeyWire msg38N05Fast).get msg38N05Fast_parses

private theorem parse_msg38N05Fast : parsePreKeyWire msg38N05Fast = some pN05 :=
  (Option.some_get msg38N05Fast_parses).symm

private theorem parse_msg38_n05 : parsePreKeyWire msg38_n05 = some pN05 := by
  rw [msg38_n05_eq_fast]; exact parse_msg38N05Fast

private def ctN05 : DY.Bytes := DY.Concat.concat o1Pure.ct (litOf [0x42#8])
private def xN05 : PreKeyRep := ⟨o1Pure.ek, ctN05, encMsg1Pure 64⟩

private def pN05MatchesSentBool : Bool :=
  match parsePreKeyWire msg38N05Fast, parsePreKeyWire sentWireFast with
  | some p, some q =>
    (msg38N05Fast.head? == some wirePrekeyTag) && (p.version == q.version) &&
    (p.preKeyId == q.preKeyId) && (p.signedPreKeyId == q.signedPreKeyId) &&
    (p.kyberPreKeyId == q.kyberPreKeyId) && (p.identityKey == q.identityKey) &&
    (p.baseKey == q.baseKey) &&
    (p.kyberCiphertext == some (kyberKey (compKyberCt0 ++ [0x42#8]))) &&
    (p.message == q.message) && (p.inner.ciphertext == q.inner.ciphertext) &&
    (p.inner.senderRatchetKey.bytes.toList == q.inner.senderRatchetKey.bytes.toList) &&
    (p.inner.pqRatchet == q.inner.pqRatchet) && (p.inner.counter == q.inner.counter) &&
    (preKeySpqrIndex p == 1)
  | _, _ => false

private theorem cert_pN05_matches_sent : pN05MatchesSentBool = true := by rfl_kernel

private theorem cert_ecKey_aux_lit :
    (0x05#8 :: lit_ikAPk == ecKey lit_ikAPk) &&
    (0x05#8 :: lit_ekPk == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ekPk).take 33 == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ikAPk).take 33 == ecKey lit_ikAPk) &&
    (lit_mac1.length == 8) = true := by rfl_kernel

private theorem cert_pN05_props :
    msg38N05Fast.head? = some wirePrekeyTag ∧ pN05.version = 4 ∧ pN05.preKeyId = none ∧
    pN05.signedPreKeyId = hbSetup.spkId ∧ pN05.kyberPreKeyId = some hbSetup.kpkId ∧
    pN05.identityKey = ecKey ikAPub_23209 ∧ pN05.baseKey = ecKey ekAPub_23209 ∧
    pN05.kyberCiphertext = some (kyberKey (compKyberCt0 ++ [0x42#8])) ∧
    pN05.message = wire1_23209 ++ mac1_23209 ∧ pN05.inner.ciphertext = ct0_23209 ∧
    pN05.inner.senderRatchetKey.bytes.toList = dhsAPub_23209 ∧
    pN05.inner.pqRatchet = pqMsg1_23209 ∧ pN05.inner.counter = 0#32 ∧
    preKeySpqrIndex pN05 = 1 ∧
    (0x05#8 :: ekAPub_23209).take 33 = ecKey ekAPub_23209 ∧
    (0x05#8 :: ikAPub_23209).take 33 = ecKey ikAPub_23209 ∧
    mac1_23209.length = 8 := by
  have hm := cert_pN05_matches_sent
  unfold pN05MatchesSentBool at hm
  rw [parse_msg38N05Fast, parse_sentWireFast] at hm
  dsimp only at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhd, hver⟩, hopk⟩, hspk⟩, hkpk⟩, hik⟩, hbk⟩, hkyb⟩, hmsg⟩, hct⟩, hsrk⟩, hpq⟩,
      hcnt⟩, hidx⟩
  obtain ⟨qs_ver, qs_opk, qs_spk, qs_kpk, _, qs_ik, qs_bk, qs_srk, qs_cnt, _,
    qs_ct, qs_pq, qs_msg, _⟩ := cert_pSent23209_props
  have haux := cert_ecKey_aux_lit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨hik_ec, hek_ec⟩, htake_ek⟩, htake_ik⟩, hm8⟩
  refine ⟨hhd, hver.trans qs_ver, hopk.trans qs_opk, hspk.trans qs_spk, hkpk.trans qs_kpk,
    ?_, ?_, hkyb, hmsg.trans qs_msg, hct.trans qs_ct, hsrk.trans qs_srk, hpq.trans qs_pq,
    hcnt.trans qs_cnt, hidx, ?_, ?_, ?_⟩
  · rw [hik, qs_ik, eq_ikAPub_lit]; exact hik_ec
  · rw [hbk, qs_bk, eq_ekAPub_lit]; exact hek_ec
  · rw [eq_ekAPub_lit]; exact htake_ek
  · rw [eq_ikAPub_lit]; exact htake_ik
  · rw [eq_mac1_lit]; exact hm8

private theorem xN05_mem_23209_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    xN05 ∈ preKeyRepresentationsOn interp r S gClean23209 (t6Clean 64) msg38_n05 := by
  have hc := hf.1.2.1; have hReal := hf.1.2.2
  obtain ⟨_, _, _, hek0, hpk24, _⟩ := gamma_gClean23209_pks S hReal
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, hpqMsg1, _, _, _, _, hct1, hwire1, hmac1, henc1⟩ :=
    gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  obtain ⟨_, hp_ver, hp_opk, hp_spkId, hp_kpkId, hp_ikA, hp_bk, hp_kybCt, hp_msg, hp_ct,
    hp_srk, hp_pq, hp_cnt, _, htake_ek, htake_ik, hm8⟩ := cert_pN05_props
  have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hkek : o1Pure.ek.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 t5_sent_25_26.1)
  have hkct0 : o1Pure.ct.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 t5_sent_25_26.2)
  have hkct : ctN05.AttackerKnows (t6Clean 64) :=
    DY.Concat.attacker_knows_concat o1Pure.ct (litOf [0x42#8]) (t6Clean 64) hkct0
      (DY.Literal.attacker_knows_literalToBytes ⟨([0x42#8].map UInt8.ofBitVec).toArray⟩ _)
  have hkmsg : (encMsg1Pure 64).AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64
    unfold lastSent at hls; split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  have hp : parsePreKeyWire msg38_n05 = some pN05 := parse_msg38_n05
  refine ⟨hkek, hkct, hkmsg,
    ⟨pN05, hp, ?_, ?_, ?_, hp_ver, ?_, ?_, ?_, ⟨false, pN05, hp, hp_opk⟩⟩,
    ⟨pN05, hp, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _, ?_, ?_,
      spqrHeaded_computeMac _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · dsimp only [xN05]; rw [hek0, hp_bk]; exact htake_ek
  · dsimp only [xN05, ctN05]; rw [gamma_concat, hct0, gamma_litOf_eq, hp_kybCt]
  · dsimp only [xN05]; rw [henc1, hp_msg]
  · rw [hf.1.1.2.2.2.2.1, hp_spkId]
  · rw [hf.1.1.2.2.2.2.2.1, hp_kpkId]
  · unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
    rw [hf.1.1.2.2.2.2.2.2.1, pubBytes_aliceId_23209 hReal, hp_ikA]; exact htake_ik
  · rw [hwire1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.take_left]
  · rw [hmac1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.drop_left]
  · rw [hct1, hp_ct]
  · dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]; rw [hpk24, hp_srk]
  · dsimp only [encSig1Pure, encSig]
    change gamma interp S gClean23209
      (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.pqMsg1Pure 64) = _
    rw [hpqMsg1, hp_pq]
  · change (0 : UInt32).toNat = pN05.inner.counter.toNat; rw [hp_cnt]; rfl
  · change (4 : UInt8).toNat = pN05.version; rw [hp_ver]; rfl

/-! ## 2. `bobTrials` on `xN05` and Implicit-Reject Key Schedule (`rejN05`, `keysN05`, `seedN05`) -/

private def rejN05 : DY.Bytes := DY.PQKem.kemRejKey (tRnd 16 64) ctN05
private def ikmN05 : DY.Bytes :=
  pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32)) (agree (dhPk (tRnd 5 32)) (tRnd 22 32))
    (agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none rejN05
private def keysN05 : HandshakeKeys := pqxdhKdf ikmN05
private def chN05 : DY.Bytes := (createChain keysN05.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
private def seedN05 : DY.Bytes := (kdfCk chN05).2
private def cks1N05 : DY.Bytes := (kdfCk chN05).1
private def saltN05 : DY.Bytes :=
  DY.Spqr.spqrChainKey keysN05.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)

private theorem ctN05_view_encap_none : ctN05.view? DY.PQKem.Encap.SubF = none := by
  dsimp only [ctN05, DY.Concat.concat]
  exact view_pack_none (F₁ := DY.Concat.Concat.SubF) (F₂ := DY.PQKem.Encap.SubF) _ (by decide)

private theorem errToOption_kemDecap_ctN05 :
    errToOption (DY.PQKem.kemDecap (tRnd 16 64) ctN05) = none := by
  unfold DY.PQKem.kemDecap DY.PQKem.instCanPQKemBytes; dsimp only; rw [ctN05_view_encap_none]; rfl

private theorem bobTrials_n05_t6Clean {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    bobTrials r (t6Clean 64) pN05 xN05 (encSig1Pure 64).2 = [] ∨
    ∃ own : List DY.Bytes,
      (∀ k ∈ own, k ∈ ([DY.Spqr.zeroKey, saltN05] : List DY.Bytes)) ∧
      bobTrials r (t6Clean 64) pN05 xN05 (encSig1Pure 64).2 =
        [{ peerIk := stA0Pure.myIk
           myIk := stA0Pure.peerIk
           extra := [keysN05.rk, keysN05.ck, keysN05.pqr, chN05, cks1N05]
           ownSalts := own
           seed? := some seedN05 }] := by
  have hp_opk : pN05.preKeyId = none := cert_pN05_props.2.2.1
  have hp_idx : preKeySpqrIndex pN05 = 1 :=
    cert_pN05_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold bobTrials
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  rw [hp_opk, hp_idx, setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4, setupPublic_eq_r0 ha hb hopk 0,
      setupPublic_eq_r0 ha hb hopk 2]
  dsimp only
  split
  · exact Or.inl rfl
  · right
    have hp0 : setupPublic r0 0 = dhPk (tRnd 0 32) :=
      setupPublic_0_bridge _ (by show "alice" ≠ "bob"; decide)
    have hp2 : setupPublic r0 2 = dhPk (tRnd 5 32) :=
      setupPublic_2_bridge _ (by show "alice" ≠ "bob"; decide)
    have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by show "alice" ≠ "bob"; decide)
    have hs1 : setupSecret r0 1 = tRnd 5 32 := by unfold setupSecret; rw [hsr]; rfl
    have hs2 : setupSecret r0 2 = tRnd 10 32 := by unfold setupSecret; rw [hsr]; rfl
    have hs4 : setupSecret r0 4 = tRnd 16 64 := by unfold setupSecret; rw [hsr]; rfl
    rw [hp0, hp2, hs1, hs2, hs4]
    have hx_ct : xN05.ct = ctN05 := rfl
    rw [hx_ct, errToOption_kemDecap_ctN05, Option.getD_none]
    have hkeys : pqxdhKdf (pqxdhIkm
        (agree (dhPk (tRnd 0 32)) (tRnd 10 32)) (agree xN05.ek (tRnd 5 32))
        (agree xN05.ek (tRnd 10 32)) (Option.map (fun x => agree xN05.ek x) none)
        (DY.PQKem.kemRejKey (tRnd 16 64) ctN05)) = keysN05 := by
      show pqxdhKdf (pqxdhIkm (agree (dhPk (tRnd 0 32)) (tRnd 10 32))
        (agree (dhPk (tRnd 22 32)) (tRnd 5 32)) (agree (dhPk (tRnd 22 32)) (tRnd 10 32))
        none rejN05) = keysN05
      rw [agree_comm (tRnd 0 32) (tRnd 10 32), agree_comm (tRnd 22 32) (tRnd 5 32),
          agree_comm (tRnd 22 32) (tRnd 10 32)]; rfl
    have hc : (createChain keysN05.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 = chN05 := by
      show (createChain keysN05.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).2 =
        (createChain keysN05.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
      rw [createChain_comm]
    have hcnt : (encSig1Pure 64).2.counter = 0 := rfl
    rw [hkeys, hc, hcnt]
    dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]
    refine ⟨_, fun k hk => ?_, rfl⟩
    rcases hrec : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keysN05.pqr spqrB2A)
        (encSig1Pure 64).2.pqRatchet 1 with _ | ⟨_, ownK⟩ <;> rw [hrec] at hk
    · cases hk
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk; subst hk
      have hown := spqrRecv_spqrInit_spqrB2A_eq_bridge hrec
      simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hown
      rw [hown]; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem gamma_rejN05_eq {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs : GhostAndSemMatchSetup interp r S gClean23209)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    gamma interp S gClean23209 rejN05 = n05DefaultRejKey := by
  obtain ⟨_, _, _, hr16, _, _, _, _, _, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hf_hb.1.2.1 hf_hb.1.2.2 hkpk
  have hct_gam : gamma interp S gClean23209 ctN05 = compKyberCt0 ++ [0x42#8] := by
    dsimp only [ctN05]; rw [gamma_concat, hct0, gamma_litOf_eq]
  have hlen_ne : (compKyberCt0 ++ [0x42#8]).length ≠ 1568 := by
    rw [List.length_append, compKyberCt0_length]; decide
  unfold rejN05 gamma; rw [gamma'_kemRejKey]; dsimp only [node]
  change S.kemDecap (gamma interp S gClean23209 (tRnd 16 64))
    (gamma interp S gClean23209 ctN05) = _
  rw [hr16, ← hf_hb.2.1.2.1, hct_gam, hgs.2.2]
  unfold kyberDecapsBytes
  have hdec : interp kyberDecapsSymbol [r.kyberSecB.drop 1, compKyberCt0 ++ [0x42#8]] =
      some n05DefaultRejKey := hf.2 _ _ hlen_ne
  rw [hdec, Option.getD_some]

/-! ## 3. Pre-Evaluated N05 Implicit-Reject Key Schedule & `PreKey3CallSpec` Extension -/

private def n05Ikm3Lit : HwBytes := dh3Lit ++ zeroSaltBytes
private def n05Ikm2Lit : HwBytes := dh2Lit ++ n05Ikm3Lit
private def n05Ikm1Lit : HwBytes := dh1Lit ++ n05Ikm2Lit
private def n05IkmLit : HwBytes := ff32Bytes ++ n05Ikm1Lit

private def n05PrkLit : HwBytes := fast_hex "f664b26476614d22214f648da083876b83937d150814d0a51b78d61e5da8ac2c"
private def n05RkLit : HwBytes := fast_hex "90ef27d172683dd952c78d1a3535211c5e2176b9911aca68f5b392972a3052f9"
private def n05CkLit : HwBytes := fast_hex "7046db34483daaf2f493f7ea6e5f09ccb43096b1079fbe00a8e3ce29b47e7a71"
private def n05PqrLit : HwBytes := fast_hex "29543a7bd86c0873461e943e59064fddd731cc3c0f050dca9d77f38e0ba8c6d7"
private def n05ChPrkLit : HwBytes := fast_hex "c48856bf390876e2beb23665333a60b3b4f74f166cd67436e0754dc7cbbcea3d"
private def n05ChRkLit : HwBytes := fast_hex "c3809cb6c0f716a722459caeabf40216596b3b11a3d398d0eb1db083eb496222"
private def n05ChLit : HwBytes := fast_hex "06fde9a596f7e7786dfd67fbc5089e9d81637f67e577a95f0eecb6a094b9c764"
private def n05Cks1Lit : HwBytes := fast_hex "dfd8f9df97da230c4bb9feae3e455468006a5f25b012c1317472e6d079ce8660"
private def n05SeedLit : HwBytes := fast_hex "d2e26e458004a38b27f70a16e2a1eb7d764ccaf4c809932ebf7aa63869d5424f"
private def n05SaltLit : HwBytes := fast_hex "a1dc73421fb8a4d88d0e0db21dbd1f639aecd56788d4d05cb7e7a3430f7f02b0"
private def n05ZPrkLit : HwBytes := fast_hex "bd71a278f6c4bfa80853fc5dd6564b234a377c840e8b87990239eea3e8060a86"
private def n05ZCkLit : HwBytes := fast_hex "a8230ee74d8af2992a76ba3dc0e2d3be1746a2e5842ae5642838578a327eba2d"
private def n05ZMkLit : HwBytes := fast_hex "a856d9e535622c5ed3ba54fcda9d4e1edba34dede5a10677a3e5bfd6d29f6e32"
private def n05ZIvLit : HwBytes := fast_hex "31bbdc419850c686adce97bf7d787977214f9d558def69648dee8a49ac28422d"
private def n05ZHmacLit : HwBytes := fast_hex "904c2bd7b70033ec956c22ef2ee7b58c91253c0450ef93df63050d5444f29681"
private def n05APrkLit : HwBytes := fast_hex "a40f85f811ffbd462fdfd63e40248878b2bad0c0f2e14e6124228dea7b3abcc6"
private def n05ACkLit : HwBytes := fast_hex "f9eb8d7fce5cd13d33d20c69b39b08a9e74bbbb16d199754e1cde5cc14f95474"
private def n05AMkLit : HwBytes := fast_hex "0fbfefae754fb925d592836357e598559d6d1ed5c4c653489f0d3d1449017a16"
private def n05AIvLit : HwBytes := fast_hex "f207c139199d0713abcadd348b92bfc61974dd50b8c7ae6aedf0d66db4ec6268"
private def n05AHmacLit : HwBytes := fast_hex "7b008fb980d08a07274be6dbad1c4b2e583edc5b08b98e9010330822aa97faa2"

private def n05ExtraSinglesLit : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := [0x42#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := compKyberCt0Lit ++ [0x42#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm3Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm2Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm1Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05IkmLit }
  , { shapeTag := 50, ai := true, isPt := false, bytes := n05PrkLit }
  , { shapeTag := 54, ai := true, isPt := false, bytes := n05ChPrkLit }
  , { shapeTag := 57, ai := true, isPt := false, bytes := n05Cks1Lit }
  , { shapeTag := 58, ai := true, isPt := false, bytes := n05SeedLit }
  , { shapeTag := 60, ai := true, isPt := false, bytes := n05ZPrkLit }
  , { shapeTag := 64, ai := true, isPt := false, bytes := n05ZHmacLit }
  , { shapeTag := 65, ai := true, isPt := false, bytes := n05ZHmacLit.take 8 }
  , { shapeTag := 70, ai := true, isPt := false, bytes := n05APrkLit }
  , { shapeTag := 74, ai := true, isPt := false, bytes := n05AHmacLit }
  , { shapeTag := 75, ai := true, isPt := false, bytes := n05AHmacLit.take 8 } ]

private def n05ExtraCandsLit : List CandEntry :=
  n05ExtraSinglesLit ++
  (hkdf123CandsOf 51 52 53 pqxdhLabelBytes n05RkLit n05CkLit n05PqrLit ++
  (hkdf12CandsOf 55 56 whisperRatchetBytes n05ChRkLit n05ChLit ++
  (hkdf123CandsOf 61 62 63 whisperMsgKeysBytes n05ZCkLit n05ZMkLit n05ZIvLit ++
   hkdf123CandsOf 71 72 73 whisperMsgKeysBytes n05ACkLit n05AMkLit n05AIvLit)))

private theorem adFast_eq_n05 : adFast = adLit := by
  have ht : adTailFast = adTailLit := by
    unfold adTailFast peerIkFast; rw [pk5Fast_eq, sentWireInner_eq]; exact eq_of_beq (by rfl_kernel)
  unfold adFast myIkFast; rw [pk0Fast_eq, ht]; exact eq_of_beq (by rfl_kernel)

private theorem encHmacFast_eq_n05 : encHmacFast = encHmacLit := by
  unfold encHmacFast; rw [akMkFast_eq, adFast_eq_n05]; exact eq_of_beq (by rfl_kernel)

private theorem eq_n05Prk : hmacSha256Fast zeroSaltBytes n05IkmLit = n05PrkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05Rk : hkdfBlock1Fast n05PrkLit pqxdhLabelBytes = n05RkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05Ck : hkdfBlock2Fast n05PrkLit pqxdhLabelBytes = n05CkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05Rk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Pqr : hkdfBlock3Fast n05PrkLit pqxdhLabelBytes = n05PqrLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05Ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05ChPrk : hmacSha256Fast n05RkLit dh4Lit = n05ChPrkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05ChRk : hkdfBlock1Fast n05ChPrkLit whisperRatchetBytes = n05ChRkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05Ch : hkdfBlock2Fast n05ChPrkLit whisperRatchetBytes = n05ChLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ChRk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Cks1 : hmacSha256Fast n05ChLit [0x02#8] = n05Cks1Lit := eq_of_beq (by rfl_kernel)
private theorem eq_n05Seed : hmacSha256Fast n05ChLit [0x01#8] = n05SeedLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05ZPrk : hmacSha256Fast zeroSaltBytes n05SeedLit = n05ZPrkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05ZCk : hkdfBlock1Fast n05ZPrkLit whisperMsgKeysBytes = n05ZCkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05ZMk : hkdfBlock2Fast n05ZPrkLit whisperMsgKeysBytes = n05ZMkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ZCk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05ZIv : hkdfBlock3Fast n05ZPrkLit whisperMsgKeysBytes = n05ZIvLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05ZMk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05ZHmac : hmacSha256Fast n05ZMkLit adLit = n05ZHmacLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05APrk : hmacSha256Fast encSaltLit n05SeedLit = n05APrkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05ACk : hkdfBlock1Fast n05APrkLit whisperMsgKeysBytes = n05ACkLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05AMk : hkdfBlock2Fast n05APrkLit whisperMsgKeysBytes = n05AMkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ACk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05AIv : hkdfBlock3Fast n05APrkLit whisperMsgKeysBytes = n05AIvLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05AMk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05AHmac : hmacSha256Fast n05AMkLit adLit = n05AHmacLit := eq_of_beq (by rfl_kernel)
private theorem eq_n05Salt :
    spqrKeyBytes (spqrChainKeyFast n05PqrLit spqrA2BBytes spqrIdx1Bytes) = n05SaltLit :=
  eq_of_beq (by rfl_kernel)

private theorem n05_mac_disjoint_lit :
    ((computeTrMacFast zeroSaltBytes n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8) &&
     (computeTrMacFast n05SaltLit n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8)) = true := by
  unfold computeTrMacFast
  rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.whisperMessageKeysBytes,
      ofByteArray_toUTF8_eq "WhisperMessageKeys"]
  rfl_kernel

private theorem allDagCands38_tag_le_42 :
    (allDagCands38.all fun c => decide (c.shapeTag ≤ 42)) = true := by
  rw [allDagCands38_eq]; rfl_kernel

private theorem n05_nocol :
    noCandCollisionHsBool (allDagCands38 ++ n05ExtraCandsLit) allDagCands38 anchorSfxs38 = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq]; rfl_kernel

private theorem mem_of_idx : ∀ {α : Type} {xs : List α} (i : Nat) {x : α},
    xs[i]? = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by injection h with h'; subst h'; exact List.mem_cons_self
  | _, _ :: _, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_idx i h)

private theorem mem_allDag_single (i : Nat) {c : CandEntry}
    (h : coreSingleCands38[i]? = some c) : c ∈ allDagCands38 :=
  List.mem_append_left _ (mem_of_idx i h)

private theorem mem_extra_single (i : Nat) {c : CandEntry}
    (h : n05ExtraSinglesLit[i]? = some c) : c ∈ allDagCands38 ++ n05ExtraCandsLit :=
  List.mem_append_right _ (List.mem_append_left _ (mem_of_idx i h))

private theorem listCovers_change_shapeFn {pts : List DY.Bytes} {sf₁ sf₂ : Nat → DY.Bytes}
    {cs : List CandEntry} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (heq : ∀ c ∈ cs, c.shapeTag ≠ 0 → sf₁ c.shapeTag = sf₂ c.shapeTag)
    (h : ListCovers pts sf₁ cs xs) : ListCovers pts sf₂ cs xs := by
  intro x hx; obtain ⟨c, hc, h1, h2, h3, h4⟩ := h x hx
  exact ⟨c, hc, h1, h2, fun hnz => (h3 hnz).trans (heq c hc hnz), h4⟩

private theorem inDag_hkdf123 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 tag3 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 t3 : HwBytes} (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : DY.Libsignal.Composed.Refinement.ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1) (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (ht3 : hkdfBlock3Fast prkBs infoBs = t3)
    (hsh1 : tag1 ≠ 0 → (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsh3 : tag3 ≠ 0 → (gamma' interp S g (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag3)
    (hsub : hkdf123CandsOf tag1 tag2 tag3 infoBs t1 t2 t3 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB)) t3 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 2 rfl))
  have dB3 : InDag interp S g pts shapeFn cs (litByte 3) [0x03#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 3 rfl))
  have dT1 := inDag_kdf hReal hprk (inDag_concat dInfo dB1 rfl (hsub (mem_of_idx 4 rfl)))
    ht1 hsh1 (hsub (mem_of_idx 9 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1]; unfold hkdfBlock2Fast at ht2; rwa [forceListBV8_eq] at ht2
  have dT2 := inDag_kdf hReal hprk
    (inDag_concat dT1 (inDag_concat dInfo dB2 rfl (hsub (mem_of_idx 5 rfl))) rfl (hsub (mem_of_idx 6 rfl)))
    hb2 hsh2 (hsub (mem_of_idx 10 rfl))
  have hb3 : hmacSha256Fast prkBs (t2 ++ (infoBs ++ [0x03#8])) = t3 := by
    rw [← ht2]; unfold hkdfBlock3Fast at ht3; rwa [forceListBV8_eq] at ht3
  have dT3 := inDag_kdf hReal hprk
    (inDag_concat dT2 (inDag_concat dInfo dB3 rfl (hsub (mem_of_idx 7 rfl))) rfl (hsub (mem_of_idx 8 rfl)))
    hb3 hsh3 (hsub (mem_of_idx 11 rfl))
  exact ⟨dT1, dT2, dT3⟩

private theorem inDag_hkdf12 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 : HwBytes} (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : DY.Libsignal.Composed.Refinement.ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1) (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (hsh1 : tag1 ≠ 0 → (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsub : hkdf12CandsOf tag1 tag2 infoBs t1 t2 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 2 rfl))
  have dT1 := inDag_kdf hReal hprk (inDag_concat dInfo dB1 rfl (hsub (mem_of_idx 3 rfl)))
    ht1 hsh1 (hsub (mem_of_idx 6 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1]; unfold hkdfBlock2Fast at ht2; rwa [forceListBV8_eq] at ht2
  have dT2 := inDag_kdf hReal hprk
    (inDag_concat dT1 (inDag_concat dInfo dB2 rfl (hsub (mem_of_idx 4 rfl))) rfl (hsub (mem_of_idx 5 rfl)))
    hb2 hsh2 (hsub (mem_of_idx 7 rfl))
  exact ⟨dT1, dT2⟩

private def termOfTagN05 (tag : Nat) : DY.Bytes :=
  if tag ≤ 42 then termOfTag38 t4 t5 64 tag
  else
    let dh4 := agree (dhPk (tRnd 10 32)) (tRnd 24 32)
    let prk := DY.KdfExtract.kdfExtract zeroSalt ikmN05
    let chPrk := DY.KdfExtract.kdfExtract keysN05.rk dh4
    let chRk := hkdfBlock1 chPrk (lit "WhisperRatchet")
    let encSalt0 := DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)
    let wmkInfo := lit "WhisperMessageKeys"
    let ad := DY.Concat.concat stA0Pure.myIk
      (DY.Concat.concat stA0Pure.peerIk (encWire t5 (canonicalStA t4) 64 (t5.length + 2)))
    let zPrk := DY.KdfExtract.kdfExtract DY.Spqr.zeroKey seedN05
    let zCk := hkdfBlock1 zPrk wmkInfo
    let zMk := hkdfBlock2 zPrk wmkInfo
    let zIv := hkdfBlock3 zPrk wmkInfo
    let zHmac := DY.KdfExtract.kdfExtract zMk ad
    let aPrk := DY.KdfExtract.kdfExtract encSalt0 seedN05
    let aCk := hkdfBlock1 aPrk wmkInfo
    let aMk := hkdfBlock2 aPrk wmkInfo
    let aIv := hkdfBlock3 aPrk wmkInfo
    let aHmac := DY.KdfExtract.kdfExtract aMk ad
    match tag with
    | 50 => prk | 51 => keysN05.rk | 52 => keysN05.ck | 53 => keysN05.pqr
    | 54 => chPrk | 55 => chRk | 56 => chN05 | 57 => cks1N05 | 58 => seedN05
    | 60 => zPrk | 61 => zCk | 62 => zMk | 63 => zIv | 64 => zHmac | 65 => DY.Trunc.trunc8 zHmac
    | 70 => aPrk | 71 => aCk | 72 => aMk | 73 => aIv | 74 => aHmac | 75 => DY.Trunc.trunc8 aHmac
    | _ => litOf []

private def shapeFnN05 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (tag : Nat) : DY.Bytes :=
  (gamma' interp S gClean23209 (termOfTagN05 tag)).shape

private theorem canonicalOut_t4_eq : canonicalOut t4 = o1Pure := by
  unfold canonicalOut Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceOut o1Pure
  rw [t4_length]; rfl

private theorem canonicalStA_t4_eq : canonicalStA t4 = stA0Pure := by
  unfold canonicalStA Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartState
    stA0Pure aliceSt
  rw [canonicalOut_t4_eq, t4_length]; rfl

private theorem encSt_t5_eq : encSt t5 (canonicalStA t4) 64 = stA1Pure 64 := by
  rw [canonicalStA_t4_eq]; unfold encSt stA1Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt
  rw [t5_length]; rfl

private theorem encWire_t5_eq :
    encWire t5 stA0Pure 64 (t5.length + 2) = (encSig1Pure 64).2.wire := by
  unfold encWire encSig1Pure encSig SyntheticRecvCommon.Dag7003Nodes.key0Pure tRnd
  rw [encSalt_self, t5_length]
  change DY.Libsignal.TripleRatchet.trHonestWireMsg (dhPk stA0Pure.dhs) stA0Pure.ns stA0Pure.pn
    (DY.SymEnc.symEnc
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B)
        (randTerm 32 64)).2.1 (kdfCk stA0Pure.cks).2).cipherKey
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B)
        (randTerm 32 64)).2.1 (kdfCk stA0Pure.cks).2).iv
      (randTerm 31 32))
    (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 64)).2.2 = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]
  rfl

private theorem encMac_t5_eq :
    Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encMac t5 stA0Pure 64 (t5.length + 2) =
      (encSig1Pure 64).2.mac := by
  unfold Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encMac
  rw [encWire_t5_eq]
  unfold encSig1Pure encSig SyntheticRecvCommon.Dag7003Nodes.key0Pure tRnd
  rw [encSalt_self, t5_length]
  change computeMac
    (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B)
      (randTerm 32 64)).2.1 (kdfCk stA0Pure.cks).2).macKey
    stA0Pure.myIk stA0Pure.peerIk _ = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]

private theorem encOut_t5_eq :
    encOut t5 (canonicalStA t4) 64 (t5.length + 2) = encMsg1Pure 64 := by
  rw [canonicalStA_t4_eq]
  unfold encOut
  rw [encWire_t5_eq, encMac_t5_eq]
  rfl

private theorem realCoins38_gClean23209 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (hc : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp) (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    RealCoins38 interp S gClean23209 t4 t5 64 := by
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, _⟩ :=
    gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, _, _, _, _, _, hwire1, _, _⟩ := gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  have h16_eq : fillFresh 16 64 = Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.fresh16_64 := by
    rfl_kernel
  have h22_eq : Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.rngEkFast =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.b0Bytes := by rfl_kernel
  have h24_eq : Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.rngDhsFast =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.dhsBytes := by rfl_kernel
  have h31_eq : Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.c1PtFast =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ptBytes := by rfl_kernel
  have h32_eq : Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits.mlkemSeed0 =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.cBBytes := by rfl_kernel
  have hwire_eq : wire1_23209 =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.sentWireInnerBytes := by
    rw [sentWireInner_eq]; exact eq_of_beq (by rfl_kernel)
  refine
    { hcl := by decide
      h0 := hr0
      h5 := hr5
      h10 := hr10
      h16 := hr16.trans h16_eq
      hek := by rw [t4_length]; exact hr22.trans h22_eq
      he0 := by rw [t4_length]; exact hr23
      hdhs := by rw [t4_length]; exact hr24.trans h24_eq
      hpt := by rw [t5_length]; exact hr31.trans h31_eq
      hcoins := by rw [t5_length]; exact hr32.trans h32_eq
      hkpk := by
        unfold gamma at hr16 ⊢; rw [gamma'_kemPk]
        dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
        change S.kemPk (gamma' interp S gClean23209 (tRnd 16 64)).bytes = compKyberPk
        rw [hr16]; exact hkpk
      hencWire := by
        rw [canonicalStA_t4_eq, encWire_t5_eq]; exact hwire1.trans hwire_eq }

private theorem pqSecrets7003_sub_proxyRoots38 :
    ∀ u ∈ pqSecrets7003, u ∈ proxyRoots38 t4 t5 64 := by
  intro u hu
  simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> (dsimp only [proxyRoots38, tRnd, randTerm]; simp)

private theorem len32_certs :
    hbAliceId.length = 32 ∧ hbBobId.length = 32 ∧ hbSpk.length = 32 ∧
    Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.b0Bytes.length = 32 ∧
    Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.dhsBytes.length = 32 := by
  decide +kernel

/-! ## 4. Full `#05` Bundle & `not_nextEventCollides_ev2_n05_real` -/

private theorem not_bobStartCollides_n05_23209_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs : GhostAndSemMatchSetup interp r S gClean23209)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S gClean23209
        (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64)) pN05 xN05 := by
  have hc := hf_hb.1.2.1; have hReal := hf_hb.1.2.2
  have ha := hf_hb.2.2.1; have hb := hf_hb.2.2.2; have hopk := hf_hb.1.1.2.1
  have hPins := realCoins38_gClean23209 hc hReal hSpqr hkpk
  have hCore := inDag_core38 (newPts := []) hc hReal hSpqr hPins
  let pts : List DY.Bytes := [randTerm t5.length 32]
  let sf38 := shapeFn38 interp S gClean23209 t4 t5 64
  let sfN05 := shapeFnN05 interp S
  let csAll := allDagCands38 ++ n05ExtraCandsLit
  have hsub : allDagCands38 ⊆ csAll := List.subset_append_left _ _
  have hsf_eq : ∀ c ∈ allDagCands38, c.shapeTag ≠ 0 → sf38 c.shapeTag = sfN05 c.shapeTag := by
    intro c hc' _
    have hle : c.shapeTag ≤ 42 :=
      of_decide_eq_true (List.all_eq_true.mp allDagCands38_tag_le_42 c hc')
    dsimp only [sf38, sfN05, shapeFn38, shapeFnN05, termOfTagN05]; simp [hle]
  have lift38 : ∀ {t : DY.Bytes} {bs : HwBytes},
      InDag interp S gClean23209 (pts ++ []) sf38 allDagCands38 t bs →
      InDag interp S gClean23209 (pts ++ []) sfN05 csAll t bs := fun h =>
    inDag_mono hsub ⟨h.1, listCovers_change_shapeFn hsf_eq h.2⟩
  have dR0 := lift38 hCore.1
  have dR5 := lift38 hCore.2.1
  have dR10 := lift38 hCore.2.2.1
  have dR16 := lift38 hCore.2.2.2.1
  have dREk := lift38 hCore.2.2.2.2.1
  have dRDhs := lift38 hCore.2.2.2.2.2.2.1
  have dRPt := lift38 hCore.2.2.2.2.2.2.2.1
  have dPkEk := lift38 hCore.2.2.2.2.2.2.2.2.2.2.1
  have dKct := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dMyIk := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dPeerIk := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncSalt38 := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncWire := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncMac := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncOut := lift38 hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hCore
  rw [canonicalOut_t4_eq] at dPkEk dKct dEncSalt38
  rw [canonicalStA_t4_eq] at dMyIk dPeerIk
  rw [encOut_t5_eq] at dEncOut
  rw [t5_length] at dRPt
  have d42 : InDag interp S gClean23209 (pts ++ []) sfN05 csAll (litOf [0x42#8]) [0x42#8] :=
    inDag_litOf (mem_extra_single 0 rfl)
  have dKctLit : InDag interp S gClean23209 (pts ++ []) sfN05 csAll o1Pure.ct compKyberCt0Lit := by
    rwa [compKyberCt0_eq] at dKct
  have dCtN05 : InDag interp S gClean23209 (pts ++ []) sfN05 csAll ctN05
      (compKyberCt0Lit ++ [0x42#8]) := inDag_concat dKctLit d42 rfl (mem_extra_single 1 rfl)
  have hProxyCov : ListCovers (pts ++ []) sfN05 allDagCands38
      (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        pqSecrets7003 ++ [randTerm 31 32]).flatMap fun t => (gamma' interp S gClean23209 t).memo) := by
    have hPR := listCovers_change_shapeFn hsf_eq
      (listCovers_proxyRoots38 (newPts := []) hc hReal hSpqr hPins)
    refine listCovers_flatMap_of_forall fun t ht => ?_
    have hmem : t ∈ proxyRoots38 t4 t5 64 := by
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((rfl | rfl | rfl) | ⟨ls, hls, htp⟩) | hsec) | rfl
      · rw [← canonicalOut_t4_eq]; dsimp only [proxyRoots38]; simp
      · rw [← canonicalOut_t4_eq]; dsimp only [proxyRoots38]; simp
      · rw [← encOut_t5_eq]; dsimp only [proxyRoots38]; simp
      · refine trStateProxyRoots_sub_proxyRoots38 t4 t5 64 (ls := ls) ?_ t htp
        rw [encSt_t5_eq, canonicalStA_t4_eq]; simpa using hls
      · exact pqSecrets7003_sub_proxyRoots38 t hsec
      · dsimp only [proxyRoots38]; rw [t5_length]; simp
    exact fun x hx => hPR x (List.mem_flatMap.mpr ⟨t, hmem, hx⟩)
  have hAnchors : ∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
      List (DY.PersistentLocalState.LocalState TRState)),
      (gamma interp S gClean23209 (stateAnchorPair ls).1 ++
        gamma interp S gClean23209 (stateAnchorPair ls).2) ∈ anchorSfxs38 := by
    intro ls hls
    have hls' : ls ∈ [⟨"alice", canonicalStA t4⟩, ⟨"alice", encSt t5 (canonicalStA t4) 64⟩] := by
      rw [encSt_t5_eq, canonicalStA_t4_eq]; exact hls
    exact anchors_mem_anchorSfxs38 hc hReal hSpqr hPins ls hls'
  have hPtsEq : plaintextTerms (visClean2 64) = pts := by
    rw [plaintextTerms_visClean2]; dsimp only [pts]; rw [t5_length]; rfl
  have hNoMemo : ∀ (newTerms : List DY.Bytes),
      (∀ t ∈ newTerms, ListCovers (pts ++ []) sfN05 csAll (gamma' interp S gClean23209 t).memo) →
      ¬ DY.Libsignal.Composed.Refinement.MemoCollisionOn interp r S gClean23209
          (fun u => u.AttackerKnows (t6Clean 64)) (t6Clean 64) (visClean2 64) newTerms [] := by
    intro newTerms hNew
    exact not_memoCollisionOn_of_candHsBool
      (storedStates_t6Clean ha hb hopk 64) (sendTerms_visClean2 64) (storedSecrets_t6Clean 64)
      hPtsEq (listCovers_flatMap_of_forall hNew)
      (by simpa [pts, t5_length] using hProxyCov) hAnchors n05_nocol
  obtain ⟨hl0, hl5, hl10, hlb0, hldhs⟩ := len32_certs
  have dDh1 := inDag_agreeDhPk (tag := 17) (pkTag1 := 10) (pkTag2 := 12)
    (pk1 := pk0Fast) (pk2 := pk10Fast) (bs := dh1Fast)
    hc hReal dR0 dR10 hl0 hl10 rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 16 rfl)) (hsub (mem_allDag_single 9 rfl))
    (hsub (mem_allDag_single 11 rfl))
  have dDh2 := inDag_agreeDhPk (tag := 18) (pkTag1 := 13) (pkTag2 := 11)
    (pk1 := pkEkFast) (pk2 := pk5Fast) (bs := dh2Fast)
    hc hReal dREk dR5 hlb0 hl5 rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 17 rfl)) (hsub (mem_allDag_single 12 rfl))
    (hsub (mem_allDag_single 10 rfl))
  have dDh3 := inDag_agreeDhPk (tag := 19) (pkTag1 := 13) (pkTag2 := 12)
    (pk1 := pkEkFast) (pk2 := pk10Fast) (bs := dh3Fast)
    hc hReal dREk dR10 hlb0 hl10 rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 18 rfl)) (hsub (mem_allDag_single 12 rfl))
    (hsub (mem_allDag_single 11 rfl))
  have dDh4 := inDag_agreeDhPk (tag := 20) (pkTag1 := 14) (pkTag2 := 12)
    (pk1 := pkDhsFast) (pk2 := pk10Fast) (bs := dh4Fast)
    hc hReal dRDhs dR10 hldhs hl10 rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 19 rfl)) (hsub (mem_allDag_single 13 rfl))
    (hsub (mem_allDag_single 11 rfl))
  rw [t4_length] at dDh2 dDh3 dDh4
  rw [dh1Fast_eq] at dDh1; rw [dh2Fast_eq] at dDh2
  rw [dh3Fast_eq] at dDh3; rw [dh4Fast_eq] at dDh4
  have dRej : InDag interp S gClean23209 (pts ++ []) sfN05 csAll rejN05 zeroSaltBytes := by
    have hrej := gamma_rejN05_eq hf hf_hb hgs hkpk
    have hdecap : S.kemDecap (gamma' interp S gClean23209 (tRnd 16 64)).bytes
        (gamma' interp S gClean23209 ctN05).bytes = zeroSaltBytes := by
      have h1 := hrej
      unfold gamma rejN05 at h1; rw [gamma'_kemRejKey] at h1; exact h1
    refine ⟨hrej, ?_⟩
    unfold rejN05; rw [gamma'_kemRejKey]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_mem_cons (hsub (mem_allDag_single 25 rfl))
      ⟨hdecap.symm, (by rw [assumedInjective_kemRejKey]; intro h; cases h),
       fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_union dR16.2 dCtN05.2)
  have dFF : InDag interp S gClean23209 (pts ++ []) sfN05 csAll
      DY.Libsignal.PQXDH.discontinuity ff32Bytes :=
    inDag_litBytes (by decide) (hsub (mem_allDag_single 20 rfl))
  have dIkm : InDag interp S gClean23209 (pts ++ []) sfN05 csAll ikmN05 n05IkmLit :=
    inDag_concat (bs := n05IkmLit) dFF
      (inDag_concat (bs := n05Ikm1Lit) dDh1
        (inDag_concat (bs := n05Ikm2Lit) dDh2
          (inDag_concat (bs := n05Ikm3Lit) dDh3 dRej rfl (mem_extra_single 2 rfl))
          rfl (mem_extra_single 3 rfl))
        rfl (mem_extra_single 4 rfl))
      rfl (mem_extra_single 5 rfl)
  have dZSalt : InDag interp S gClean23209 (pts ++ []) sfN05 csAll zeroSalt zeroSaltBytes :=
    inDag_litBytes (by decide) (hsub (mem_allDag_single 25 rfl))
  have dN05Prk := inDag_kdf (tag := 50) hReal dZSalt dIkm eq_n05Prk (fun _ => rfl)
    (mem_extra_single 6 rfl)
  obtain ⟨dN05Rk, dN05Ck, dN05Pqr⟩ := inDag_hkdf123 (tag1 := 51) (tag2 := 52) (tag3 := 53)
    (infoB := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8)
    hReal dN05Prk (ofByteArray_toUTF8_eq _) eq_n05Rk eq_n05Ck eq_n05Pqr
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ hc' => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc')))
  have dN05ChPrk := inDag_kdf (tag := 54) hReal dN05Rk dDh4 eq_n05ChPrk (fun _ => rfl)
    (mem_extra_single 7 rfl)
  obtain ⟨_, dN05Ch⟩ := inDag_hkdf12 (tag1 := 55) (tag2 := 56) (infoB := "WhisperRatchet".toUTF8)
    hReal dN05ChPrk (ofByteArray_toUTF8_eq _) eq_n05ChRk eq_n05Ch (fun _ => rfl) (fun _ => rfl)
    (fun _ hc' => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hc'))))
  have dB1 : InDag interp S gClean23209 (pts ++ []) sfN05 csAll (litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_allDag_single 47 rfl))
  have dB2 : InDag interp S gClean23209 (pts ++ []) sfN05 csAll (litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_allDag_single 48 rfl))
  have dN05Cks1 : InDag interp S gClean23209 (pts ++ []) sfN05 csAll cks1N05 n05Cks1Lit :=
    inDag_kdf (tag := 57) hReal dN05Ch dB2 eq_n05Cks1 (fun _ => rfl) (mem_extra_single 8 rfl)
  have dN05Seed : InDag interp S gClean23209 (pts ++ []) sfN05 csAll seedN05 n05SeedLit :=
    inDag_kdf (tag := 58) hReal dN05Ch dB1 eq_n05Seed (fun _ => rfl) (mem_extra_single 9 rfl)
  have hWireEq : (encSig1Pure 64).2.wire = encWire t5 (canonicalStA t4) 64 (t5.length + 2) := by
    rw [canonicalStA_t4_eq, encWire_t5_eq]
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  have hparse : parseTrSignalMsg xN05.msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) _ (tRnd 31 32)
  rw [hparse]; dsimp only
  rw [runTrace_ssClean2 ha hb hopk, honestSaltsOf_ssClean2 ha hb hopk]
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_of_view_none ctN05_view_encap_none hkm
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, _, hsingleton⟩
    · rw [hnil, List.flatMap_nil, List.append_nil] at hmemo
      refine hNoMemo [o1Pure.ek, ctN05, encMsg1Pure 64] (fun t ht => ?_) hmemo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact dPkEk.2
      · exact dCtN05.2
      · exact dEncOut.2
    · rw [hsingleton] at hmemo
      have dAd := inDag_concat (bs := adFast) dMyIk
        (inDag_concat (bs := adTailFast) dPeerIk dEncWire rfl (hsub (mem_allDag_single 39 rfl)))
        rfl (hsub (mem_allDag_single 40 rfl))
      rw [adFast_eq_n05] at dAd
      have dEncSaltLit : InDag interp S gClean23209 (pts ++ []) sfN05 csAll
          (DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)) encSaltLit := by
        rwa [encSaltFast_eq] at dEncSalt38
      have dN05ZPrk := inDag_kdf (tag := 60) hReal dZSalt dN05Seed eq_n05ZPrk (fun _ => rfl)
        (mem_extra_single 10 rfl)
      obtain ⟨dN05ZCk, dN05ZMk, dN05ZIv⟩ := inDag_hkdf123 (tag1 := 61) (tag2 := 62) (tag3 := 63)
        (infoB := "WhisperMessageKeys".toUTF8) hReal dN05ZPrk (ofByteArray_toUTF8_eq _)
        eq_n05ZCk eq_n05ZMk eq_n05ZIv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ hc' => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hc')))))
      have dN05ZMac := inDag_trunc8 (tag := 65)
        (inDag_kdf (tag := 64) hReal dN05ZMk dAd eq_n05ZHmac (fun _ => rfl) (mem_extra_single 11 rfl))
        rfl (fun _ => rfl) (mem_extra_single 12 rfl)
      have dN05APrk := inDag_kdf (tag := 70) hReal dEncSaltLit dN05Seed eq_n05APrk (fun _ => rfl)
        (mem_extra_single 13 rfl)
      obtain ⟨dN05ACk, dN05AMk, dN05AIv⟩ := inDag_hkdf123 (tag1 := 71) (tag2 := 72) (tag3 := 73)
        (infoB := "WhisperMessageKeys".toUTF8) hReal dN05APrk (ofByteArray_toUTF8_eq _)
        eq_n05ACk eq_n05AMk eq_n05AIv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ hc' => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hc')))))
      have dN05AMac := inDag_trunc8 (tag := 75)
        (inDag_kdf (tag := 74) hReal dN05AMk dAd eq_n05AHmac (fun _ => rfl) (mem_extra_single 14 rfl))
        rfl (fun _ => rfl) (mem_extra_single 15 rfl)
      refine hNoMemo _ (fun t ht => ?_) hmemo
      simp only [xN05, trialTerms, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.append_nil, List.mem_append, List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
      · exact dPkEk.2
      · exact dCtN05.2
      · exact dEncOut.2
      · exact dN05Rk.2
      · exact dN05Ck.2
      · exact dN05Pqr.2
      · exact dN05Ch.2
      · exact dN05Cks1.2
      · exact dN05ZCk.2
      · exact dN05ZMk.2
      · exact dN05ZIv.2
      · rw [hWireEq]; exact dN05ZMac.2
      · rw [symDec_symEnc_mem_eq hdec0]; exact dRPt.2
      · exact dN05ACk.2
      · exact dN05AMk.2
      · exact dN05AIv.2
      · rw [hWireEq]; exact dN05AMac.2
      · rw [symDec_symEnc_mem_eq hdec1]; exact dRPt.2
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, hown_sub, hsingleton⟩
    · rw [hnil] at hmac; exact not_macTagForgeryOrCollision_nil hmac
    · rw [hsingleton] at hmac
      have hmd := n05_mac_disjoint_lit
      simp only [Bool.and_eq_true, bne_iff_ne] at hmd
      have hMacEq : (encSig1Pure 64).2.mac =
          Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encMac t5 (canonicalStA t4) 64
            (t5.length + 2) := by
        rw [canonicalStA_t4_eq, encMac_t5_eq]
      refine not_macTagForgeryOrCollision_of_ne (fun ctx hctx seed hseed k hk => ?_) hmac
      rcases List.mem_singleton.mp hctx with rfl
      injection hseed with hseed'; subst hseed'; dsimp only
      rw [gamma_computeMac_trMsgKeys_real S gClean23209 hReal,
          dN05Seed.1, dMyIk.1, dPeerIk.1, hWireEq, dEncWire.1, hMacEq, dEncMac.1,
          myIkFast, peerIkFast, Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encMacFast,
          pk0Fast_eq, pk5Fast_eq, sentWireInner_eq, encHmacFast_eq_n05]
      have hk_cases := hown_sub k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_cases
      rcases hk_cases with rfl | rfl
      · dsimp only
        have hZKey : gamma interp S gClean23209 DY.Spqr.zeroKey = zeroSaltBytes := dZSalt.1
        rw [hZKey]; exact hmd.1
      · dsimp only
        have hsalt : gamma interp S gClean23209 saltN05 = n05SaltLit := by
          unfold saltN05
          have hPqr : gamma interp S gClean23209 keysN05.pqr = n05PqrLit := dN05Pqr.1
          rw [gamma_spqrChainKey_real interp gClean23209 hSpqr, hPqr]
          have ha2b : gamma interp S gClean23209 spqrA2B = spqrA2BBytes :=
            (Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_literalToBytes_eq interp S gClean23209 _).trans
              (by decide +kernel)
          have hidx1 : gamma interp S gClean23209 (DY.Spqr.spqrIdx 1) = spqrIdx1Bytes :=
            (Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_literalToBytes_eq interp S gClean23209 _).trans
              (by decide +kernel)
          rw [ha2b, hidx1]
          exact eq_n05Salt
        rw [hsalt]; exact hmd.2

/-- Refutes `NextEventCollides` at Call 2 (`evRecv msg38_n05`) after the clean 2-call prefix
`[.run evInit, .run evSend]` under `CliSetupMatchesRealPinnedN05 setup` and `RealSpqrSemantics S`. -/
theorem not_nextEventCollides_ev2_n05_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis [.run evInit, .run evSend]) :
    ¬ NextEventCollides interp r S g ss vis [.run evInit, .run evSend] (evRecv msg38_n05) := by
  have hf_hb := fits_hbSetup_of_n05 hf
  obtain ⟨hgs, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf_hb hex.1
  have hhd : msg38N05Fast.head? = some wirePrekeyTag := cert_pN05_props.1
  obtain ⟨body, hcons⟩ : ∃ body, msg38N05Fast = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? hhd⟩
  have hin : (evRecv msg38_n05).input = wirePrekeyTag :: body :=
    msg38_n05_eq_fast.trans hcons
  have hp : parsePreKeyWire (wirePrekeyTag :: body) = some pN05 := by
    rw [← hcons, ← msg38_n05_eq_fast]; exact parse_msg38_n05
  exact not_nextEventCollides_accepted_prekey rfl hin hp
    (not_knownBaseKeyOn_of_no_recv hf_hb.1.1.1 hex rfl)
    (not_preKeyStartCollidesOrRejects_of_clean
      (explains_clean2_23209_real hf_hb hSpqr hex.1)
      not_readCollisionCli_ssClean2_23209_real
      (by rw [← hcons, ← msg38_n05_eq_fast,
              runTrace_ssClean2 hf_hb.2.2.1 hf_hb.2.2.2 hf_hb.1.1.2.1]
          exact xN05_mem_23209_real hf_hb hSpqr hkpk)
      (not_bobStartCollides_n05_23209_real hf hf_hb hgs hSpqr hkpk))

end Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo
