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
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Actions.PersistentLocalState
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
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
`CliSetupMatchesRealPinnedN05 setup` and `RealSpqrSemantics S`:
1. Constructs the attacker-producible prekey representation
   `xN05 := ⟨o1Pure.ek, DY.Concat.concat o1Pure.ct (litOf [0x42#8]), encMsg1Pure 64⟩` on the clean
   2-step trace `(gClean23209, ssClean2 64, visClean2 64)` (`t6Clean 64`).
2. Refutes `KyberMismatchOn` via `not_kyberMismatchOn_of_view_none` (`ctN05` is a `Concat` term, not
   headed by `Encap.SubF`).
3. Reduces `bobTrials` on `xN05` to the implicit-reject key `rejN05 := kemRejKey (tRnd 16 64) ctN05`
   (`γ rejN05 = n05DefaultRejKey` via `CliSetupMatchesRealPinnedN05`), refutes
   `MacTagForgeryOrCollision` via `not_macTagForgeryOrCollision_of_ne`, and refutes
   `MemoCollisionOn` via `not_memoCollisionOn_of_safeMemoReal`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo

unseal DY.Bytes
attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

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
  (RecvChain TRState computeMac consumeMessageKey createChain hmac kdfCk lit litByte
   messageVersion parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup
   OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup Step VisEntry assumedInjective
   bobTrials concretizeAll concretizeSpqrSendState ecKey gamma gamma' getMessageSentAt_attackerKnows
   honestSaltsOf kyberDecapsBytes kyberKey lastSent litOf node ofByteArray opaqueNode
   parsePreKeyWire plaintextTerms preKeyRepresentationsOn preKeySpqrIndex prefixTerms principalTerms
   randTerm runTrace secretBytes setupPublic setupSecret spqrKeyBytes spqrKeyNode storedSecrets
   storedStates trialTerms)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection (CliSetupMatchesReal fillFresh natBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (CliSetupMatchesRealPinnedN05 msg38N05Fast msg38_n05 msg38_n05_eq_fast n05DefaultRejKey setup)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean2_23209_real pubBytes_aliceId_23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1 gamma_gClean23209_pks
   gamma_gClean23209_rands ghostAndSemMatchSetup_gClean23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (SafeMemoReal masterCandOk not_memoCollisionOn_of_safeMemoReal
   not_readCollisionCli_ssClean2_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec c1PtFast cert_pSent23209_props computeTrMacFastLocal
   computeTrMacFast_eq_local ct0_23209 dhsAPub_23209 discontinuityBytes ekAPub_23209 hbSetup
   ikAPub_23209 ikBPub_23209 localWhisperMessageKeysBytes mac1_23209 pSent23209 parse_sentWireFast
   pqMsg1_23209 pqr_23209 pqxdhLabelBytes realSpqrSendState_23209 rngDhsFast rngEkFast spqrA0_23209
   spqrA1_23209 spqrA2BBytes spqrB2ABytes spqrIdx1Bytes utf8HwBytes whisperRatchetBytes
   wire1_23209 zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemPk gamma'_kemRejKey gamma'_litOf gamma'_literalToBytes gamma'_randTerm_nz
   gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real gamma_concat
   gamma_dhPk_real gamma_hmac_real gamma_litOf_eq gamma_randTerm_nz gamma_symEnc_real gamma_trunc8
   hmacSha256Fast x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry assumedInjective_kemRejKey assumedInjective_lit assumedInjective_litOf
   assumedInjective_trWireMsg computeTrMacFast gamma_computeMac_trMsgKeys_real gamma_litByte_eq
   gamma_literalToBytes_eq not_kyberMismatchOn_of_view_none not_macTagForgeryOrCollision_nil
   not_macTagForgeryOrCollision_of_ne)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma_spqrChainKey_real
   spqrChainKeyFast spqrInitFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean m1Clean_props
   plaintextTerms_visClean2 r0 runTrace_ssClean2 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 spqrHeaded_computeMac ssClean2 storedSecrets_t6Clean storedStates_t6Clean
   t5_sent_25_26 t6Clean visClean2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (encMsg1Pure encSig1Pure key0Pure o1Pure stA0Pure stA1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_append_eq
   concatPrefixes_cons concatPrefixes_nil serialize_local_pqxdh_eq_bridge setupPublic_0_bridge
   setupPublic_2_bridge setupPublic_6_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq spqrRecv_spqrInit_spqrB2A_eq_bridge uint32_serialize_singleton
   view_pack_none x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_nextEventCollides_accepted_prekey not_preKeyStartCollidesOrRejects_of_clean)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t5)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm aliceSt createChain_comm encSig encSt parse_encMsg)

section HexElab
open Lean (Expr mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private meta def mkBVExpr (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

private meta def mkByteListFromHex (s : String) : Expr := Id.run do
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let arr := s.toByteArray
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi := hexNib (Char.ofNat (arr.get! (2 * revIdx)).toNat)
    let lo := hexNib (Char.ofNat (arr.get! (2 * revIdx + 1)).toNat)
    let v := 16 * hi + lo
    acc := mkApp3 (mkConst ``List.cons [0]) bv8 (mkBVExpr 8 v) acc
  return acc

end HexElab

local elab "fast_hex_chunks " "[" chunks:str,* "]" : term => do
  let strs := chunks.getElems.map (·.getString)
  return mkByteListFromHex (String.join strs.toList)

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
private def lit_mac1 : HwBytes := fast_hex_chunks ["e92926fbc7cfaa39"]

private theorem eq_ikAPub_lit : ikAPub_23209 = lit_ikAPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekAPub_lit : ekAPub_23209 = lit_ekPk := eq_of_beq (by rfl_kernel)
private theorem eq_mac1_lit : mac1_23209 = lit_mac1 := eq_of_beq (by rfl_kernel)

/-! ## 1. `pN05`, `xN05`, and Membership in `preKeyRepresentationsOn` -/

private theorem setup_clear_eq_hbSetup :
    { setup with kyberCts := [] } = { hbSetup with kyberCts := [] } :=
  rfl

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
  rw [msg38_n05_eq_fast]
  exact parse_msg38N05Fast

private def ctN05 : DY.Bytes := DY.Concat.concat o1Pure.ct (litOf [0x42#8])

private def xN05 : PreKeyRep := ⟨o1Pure.ek, ctN05, encMsg1Pure 64⟩

private def pN05MatchesSentBool : Bool :=
  match parsePreKeyWire msg38N05Fast, parsePreKeyWire sentWireFast with
  | some p, some q =>
    (msg38N05Fast.head? == some wirePrekeyTag) &&
    (p.version == q.version) &&
    (p.preKeyId == q.preKeyId) &&
    (p.signedPreKeyId == q.signedPreKeyId) &&
    (p.kyberPreKeyId == q.kyberPreKeyId) &&
    (p.identityKey == q.identityKey) &&
    (p.baseKey == q.baseKey) &&
    (p.kyberCiphertext == some (kyberKey (compKyberCt0 ++ [0x42#8]))) &&
    (p.message == q.message) &&
    (p.inner.ciphertext == q.inner.ciphertext) &&
    (p.inner.senderRatchetKey.bytes.toList == q.inner.senderRatchetKey.bytes.toList) &&
    (p.inner.pqRatchet == q.inner.pqRatchet) &&
    (p.inner.counter == q.inner.counter) &&
    (preKeySpqrIndex p == 1)
  | _, _ => false

private theorem cert_pN05_matches_sent : pN05MatchesSentBool = true := by
  rfl_kernel

private theorem cert_ecKey_aux_lit :
    (0x05#8 :: lit_ikAPk == ecKey lit_ikAPk) &&
    (0x05#8 :: lit_ekPk == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ekPk).take 33 == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ikAPk).take 33 == ecKey lit_ikAPk) &&
    (lit_mac1.length == 8) = true := by
  rfl_kernel

private theorem cert_pN05_props :
    msg38N05Fast.head? = some wirePrekeyTag ∧
    pN05.version = 4 ∧
    pN05.preKeyId = none ∧
    pN05.signedPreKeyId = hbSetup.spkId ∧
    pN05.kyberPreKeyId = some hbSetup.kpkId ∧
    pN05.identityKey = ecKey ikAPub_23209 ∧
    pN05.baseKey = ecKey ekAPub_23209 ∧
    pN05.kyberCiphertext = some (kyberKey (compKyberCt0 ++ [0x42#8])) ∧
    pN05.message = wire1_23209 ++ mac1_23209 ∧
    pN05.inner.ciphertext = ct0_23209 ∧
    pN05.inner.senderRatchetKey.bytes.toList = dhsAPub_23209 ∧
    pN05.inner.pqRatchet = pqMsg1_23209 ∧
    pN05.inner.counter = 0#32 ∧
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
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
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
    unfold lastSent at hls
    split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  have hp : parsePreKeyWire msg38_n05 = some pN05 := parse_msg38_n05
  have hspkId : r.spkId = hbSetup.spkId := hf.1.1.2.2.2.2.1
  have hkpkId : r.kpkId = hbSetup.kpkId := hf.1.1.2.2.2.2.2.1
  have hs0 : secretBytes r 0 = hbSetup.aliceId := hf.1.1.2.2.2.2.2.2.1
  have hpubA := pubBytes_aliceId_23209 hReal
  refine ⟨hkek, hkct, hkmsg,
    ⟨pN05, hp, ?_, ?_, ?_, hp_ver, ?_, ?_, ?_, ⟨false, pN05, hp, hp_opk⟩⟩,
    ⟨pN05, hp, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _, ?_, ?_,
      spqrHeaded_computeMac _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · dsimp only [xN05]; rw [hek0, hp_bk]; exact htake_ek
  · dsimp only [xN05, ctN05]; rw [gamma_concat, hct0, gamma_litOf_eq, hp_kybCt]
  · dsimp only [xN05]; rw [henc1, hp_msg]
  · rw [hspkId, hp_spkId]
  · rw [hkpkId, hp_kpkId]
  · unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
    rw [hs0, hpubA, hp_ikA]; exact htake_ik
  · rw [hwire1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.take_left]
  · rw [hmac1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.drop_left]
  · rw [hct1, hp_ct]
  · dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]; rw [hpk24, hp_srk]
  · dsimp only [encSig1Pure, encSig]
    change gamma interp S gClean23209 (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.pqMsg1Pure 64) = _
    rw [hpqMsg1, hp_pq]
  · change (0 : UInt32).toNat = pN05.inner.counter.toNat; rw [hp_cnt]; rfl
  · change (4 : UInt8).toNat = pN05.version; rw [hp_ver]; rfl

/-! ## 2. `bobTrials` on `xN05` and Implicit-Reject Key Schedule (`rejN05`, `keysN05`, `seedN05`) -/

private def rejN05 : DY.Bytes := DY.PQKem.kemRejKey (tRnd 16 64) ctN05

private def keysN05 : HandshakeKeys :=
  pqxdhKdf (pqxdhIkm
    (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
    (agree (dhPk (tRnd 5 32)) (tRnd 22 32))
    (agree (dhPk (tRnd 10 32)) (tRnd 22 32))
    none rejN05)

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
  unfold DY.PQKem.kemDecap DY.PQKem.instCanPQKemBytes
  dsimp only
  rw [ctN05_view_encap_none]
  rfl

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
  rw [hp_opk, hp_idx,
      setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4,
      setupPublic_eq_r0 ha hb hopk 0, setupPublic_eq_r0 ha hb hopk 2]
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
        (agree (dhPk (tRnd 0 32)) (tRnd 10 32))
        (agree xN05.ek (tRnd 5 32))
        (agree xN05.ek (tRnd 10 32))
        (Option.map (fun x => agree xN05.ek x) none)
        (DY.PQKem.kemRejKey (tRnd 16 64) ctN05)) = keysN05 := by
      show pqxdhKdf (pqxdhIkm
        (agree (dhPk (tRnd 0 32)) (tRnd 10 32))
        (agree (dhPk (tRnd 22 32)) (tRnd 5 32))
        (agree (dhPk (tRnd 22 32)) (tRnd 10 32))
        none rejN05) = keysN05
      rw [agree_comm (tRnd 0 32) (tRnd 10 32),
          agree_comm (tRnd 22 32) (tRnd 5 32),
          agree_comm (tRnd 22 32) (tRnd 10 32)]
      rfl
    rw [hkeys]
    have hc : (createChain keysN05.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 = chN05 := by
      show (createChain keysN05.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).2 =
        (createChain keysN05.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
      rw [createChain_comm]
    rw [hc]
    have hcnt : (encSig1Pure 64).2.counter = 0 := rfl
    rw [hcnt]
    dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]
    refine ⟨_, fun k hk => ?_, rfl⟩
    rcases hrec : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keysN05.pqr spqrB2A)
        (encSig1Pure 64).2.pqRatchet 1 with _ | ⟨_, ownK⟩ <;> rw [hrec] at hk
    · cases hk
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk
      have hown := spqrRecv_spqrInit_spqrB2A_eq_bridge hrec
      simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hown
      rw [hown]; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem hbSetup_kyberPk_eq : hbSetup.kyberPk = compKyberPk := by
  decide +kernel

private theorem gamma_rejN05_eq {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs : GhostAndSemMatchSetup interp r S gClean23209)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    gamma interp S gClean23209 rejN05 = n05DefaultRejKey := by
  have hc := hf_hb.1.2.1
  have hReal := hf_hb.1.2.2
  obtain ⟨_, _, _, hr16, _, _, _, _, _, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hc hReal hkpk
  have hct_gam : gamma interp S gClean23209 ctN05 = compKyberCt0 ++ [0x42#8] := by
    dsimp only [ctN05]
    rw [gamma_concat, hct0, gamma_litOf_eq]
  have hsec4 : secretBytes r 4 = fillFresh 16 64 := hf_hb.2.1.2.1
  have hlen_ne : (compKyberCt0 ++ [0x42#8]).length ≠ 1568 := by
    rw [List.length_append, compKyberCt0_length]; decide
  unfold rejN05 gamma
  rw [gamma'_kemRejKey]
  dsimp only [node]
  change S.kemDecap (gamma interp S gClean23209 (tRnd 16 64))
    (gamma interp S gClean23209 ctN05) = _
  rw [hr16, ← hsec4, hct_gam, hgs.2.2]
  unfold kyberDecapsBytes
  have hdec : interp kyberDecapsSymbol [r.kyberSecB.drop 1, compKyberCt0 ++ [0x42#8]] =
      some n05DefaultRejKey :=
    hf.2 _ _ hlen_ne
  rw [hdec, Option.getD_some]

/-! ## 3. Concrete `#05` Byte Schedule & `MacTagForgeryOrCollision` Refutation -/

private def bs_b0 : HwBytes := [0x00#8]
private def bs_b1 : HwBytes := [0x01#8]
private def bs_b2 : HwBytes := [0x02#8]
private def bs_b3 : HwBytes := [0x03#8]
private def bs_b5 : HwBytes := [0x05#8]
private def bs_42 : HwBytes := [0x42#8]
private def aliceUtf8Fast : HwBytes := utf8HwBytes "alice"
private def bobUtf8Fast : HwBytes := utf8HwBytes "bob"

private def bs_ikASk : HwBytes := hbSetup.aliceId
private def bs_ikBSk : HwBytes := hbSetup.bobId
private def bs_spkBSk : HwBytes := hbSetup.spk
private def bs_pqskB : HwBytes := fillFresh 16 64
private def bs_ekSk : HwBytes := rngEkFast
private def bs_kyberEnt : HwBytes := compKyberE0
private def bs_dhsASk : HwBytes := rngDhsFast
private def bs_coins1 : HwBytes := mlkemSeed0
private def bs_pt1 : HwBytes := c1PtFast

private def bs_ikAPk : HwBytes := x25519PubBytesFast bs_ikASk
private def bs_ikBPk : HwBytes := x25519PubBytesFast bs_ikBSk
private def bs_spkBPk : HwBytes := x25519PubBytesFast bs_spkBSk
private def bs_ekPk : HwBytes := x25519PubBytesFast bs_ekSk
private def bs_dhsAPk : HwBytes := x25519PubBytesFast bs_dhsASk
private def bs_serIkA : HwBytes := bs_b5 ++ bs_ikAPk
private def bs_serIkB : HwBytes := bs_b5 ++ bs_ikBPk

private def bs_dh1 : HwBytes := x25519DhBytesFast bs_ikASk bs_spkBPk
private def bs_dh2 : HwBytes := x25519DhBytesFast bs_ekSk bs_ikBPk
private def bs_dh3 : HwBytes := x25519DhBytesFast bs_ekSk bs_spkBPk
private def bs_dhInit : HwBytes := x25519DhBytesFast bs_dhsASk bs_spkBPk

private def bs_pq1 : HwBytes := pqxdhLabelBytes ++ bs_b1
private def bs_pq2 : HwBytes := pqxdhLabelBytes ++ bs_b2
private def bs_pq3 : HwBytes := pqxdhLabelBytes ++ bs_b3
private def bs_wr1 : HwBytes := whisperRatchetBytes ++ bs_b1
private def bs_wr2 : HwBytes := whisperRatchetBytes ++ bs_b2
private def bs_wmk1 : HwBytes := localWhisperMessageKeysBytes ++ bs_b1
private def bs_wmk2 : HwBytes := localWhisperMessageKeysBytes ++ bs_b2
private def bs_wmk3 : HwBytes := localWhisperMessageKeysBytes ++ bs_b3

private def bs_pqIkm3 : HwBytes := bs_dh3 ++ compKyberSs0
private def bs_pqIkm2 : HwBytes := bs_dh2 ++ bs_pqIkm3
private def bs_pqIkm1 : HwBytes := bs_dh1 ++ bs_pqIkm2
private def bs_pqIkm : HwBytes := discontinuityBytes ++ bs_pqIkm1
private def bs_pqPrk : HwBytes := hmacSha256Fast zeroSaltBytes bs_pqIkm
private def bs_keysRk : HwBytes := hmacSha256Fast bs_pqPrk bs_pq1
private def bs_keysC2 : HwBytes := bs_keysRk ++ bs_pq2
private def bs_keysCk : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC2
private def bs_keysC3 : HwBytes := bs_keysCk ++ bs_pq3
private def bs_keysPqr : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC3

private def bs_stA0Prk : HwBytes := hmacSha256Fast bs_keysRk bs_dhInit
private def bs_stA0Rk : HwBytes := hmacSha256Fast bs_stA0Prk bs_wr1
private def bs_stA0C2 : HwBytes := bs_stA0Rk ++ bs_wr2
private def bs_stA0Cks : HwBytes := hmacSha256Fast bs_stA0Prk bs_stA0C2
private def bs_stA0Sid : HwBytes := bs_dhsAPk ++ bs_keysRk

private def bs_salt1 : HwBytes := spqrKeyBytes (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx1Bytes)
private def bs_seed1 : HwBytes := hmacSha256Fast bs_stA0Cks bs_b1
private def bs_stA1Cks : HwBytes := hmacSha256Fast bs_stA0Cks bs_b2

private def trMsgKeysPrkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast bsSalt bsSeed
private def trMsgKeysCkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) bs_wmk1
private def trMsgKeysMkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2)
private def trMsgKeysIvBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3)
private def computeMacBs (bsMk bsA bsB bsW : HwBytes) : HwBytes :=
  (hmacSha256Fast bsMk (bsA ++ (bsB ++ bsW))).take 8

private def bs_ct1 : HwBytes :=
  aesCbcEncryptFast (trMsgKeysCkBs bs_salt1 bs_seed1) (trMsgKeysIvBs bs_salt1 bs_seed1) bs_pt1
private def bs_wire1 : HwBytes := wire1_23209
private def bs_m1 : HwBytes := wire1_23209 ++ mac1_23209
private def bs_ctN05 : HwBytes := compKyberCt0 ++ bs_42

-- `#05` implicit-reject trial schedule (`n05DefaultRejKey`)
private def bs_n05Ikm3 : HwBytes := bs_dh3 ++ n05DefaultRejKey
private def bs_n05Ikm2 : HwBytes := bs_dh2 ++ bs_n05Ikm3
private def bs_n05Ikm1 : HwBytes := bs_dh1 ++ bs_n05Ikm2
private def bs_n05Ikm : HwBytes := discontinuityBytes ++ bs_n05Ikm1
private def bs_n05Prk : HwBytes := hmacSha256Fast zeroSaltBytes bs_n05Ikm
private def bs_n05Rk : HwBytes := hmacSha256Fast bs_n05Prk bs_pq1
private def bs_n05KeysC2 : HwBytes := bs_n05Rk ++ bs_pq2
private def bs_n05Ck : HwBytes := hmacSha256Fast bs_n05Prk bs_n05KeysC2
private def bs_n05KeysC3 : HwBytes := bs_n05Ck ++ bs_pq3
private def bs_n05Pqr : HwBytes := hmacSha256Fast bs_n05Prk bs_n05KeysC3
private def bs_n05ChPrk : HwBytes := hmacSha256Fast bs_n05Rk bs_dhInit
private def bs_n05ChRk : HwBytes := hmacSha256Fast bs_n05ChPrk bs_wr1
private def bs_n05ChC2 : HwBytes := bs_n05ChRk ++ bs_wr2
private def bs_n05Ch : HwBytes := hmacSha256Fast bs_n05ChPrk bs_n05ChC2
private def bs_n05Seed : HwBytes := hmacSha256Fast bs_n05Ch bs_b1
private def bs_n05Cks1 : HwBytes := hmacSha256Fast bs_n05Ch bs_b2
private def bs_n05Salt : HwBytes :=
  spqrKeyBytes (spqrChainKeyFast bs_n05Pqr spqrA2BBytes spqrIdx1Bytes)

private def lit_dh1 : HwBytes :=
  fast_hex_chunks ["3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"]
private def lit_dh2 : HwBytes :=
  fast_hex_chunks ["f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"]
private def lit_dh3 : HwBytes :=
  fast_hex_chunks ["e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"]
private def lit_dhInit : HwBytes :=
  fast_hex_chunks ["bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"]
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
private def lit_ct1 : HwBytes :=
  fast_hex_chunks ["fca4e87c39d39d1f29f41085ec2a6c7c"]
private def lit_wire1 : HwBytes := fast_hex_chunks [
  "440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210",
  "fca4e87c39d39d1f29f41085ec2a6c7c2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf9",
  "8b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"
]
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
private def lit_n05Prk : HwBytes :=
  fast_hex_chunks ["f664b26476614d22214f648da083876b83937d150814d0a51b78d61e5da8ac2c"]
private def lit_n05Rk : HwBytes :=
  fast_hex_chunks ["90ef27d172683dd952c78d1a3535211c5e2176b9911aca68f5b392972a3052f9"]
private def lit_n05Ck : HwBytes :=
  fast_hex_chunks ["7046db34483daaf2f493f7ea6e5f09ccb43096b1079fbe00a8e3ce29b47e7a71"]
private def lit_n05Pqr : HwBytes :=
  fast_hex_chunks ["29543a7bd86c0873461e943e59064fddd731cc3c0f050dca9d77f38e0ba8c6d7"]
private def lit_n05ChPrk : HwBytes :=
  fast_hex_chunks ["c48856bf390876e2beb23665333a60b3b4f74f166cd67436e0754dc7cbbcea3d"]
private def lit_n05ChRk : HwBytes :=
  fast_hex_chunks ["c3809cb6c0f716a722459caeabf40216596b3b11a3d398d0eb1db083eb496222"]
private def lit_n05Ch : HwBytes :=
  fast_hex_chunks ["06fde9a596f7e7786dfd67fbc5089e9d81637f67e577a95f0eecb6a094b9c764"]
private def lit_n05Seed : HwBytes :=
  fast_hex_chunks ["d2e26e458004a38b27f70a16e2a1eb7d764ccaf4c809932ebf7aa63869d5424f"]
private def lit_n05Cks1 : HwBytes :=
  fast_hex_chunks ["dfd8f9df97da230c4bb9feae3e455468006a5f25b012c1317472e6d079ce8660"]
private def lit_n05Salt : HwBytes :=
  fast_hex_chunks ["a1dc73421fb8a4d88d0e0db21dbd1f639aecd56788d4d05cb7e7a3430f7f02b0"]
private def lit_tg70_prk : HwBytes :=
  fast_hex_chunks ["a40f85f811ffbd462fdfd63e40248878b2bad0c0f2e14e6124228dea7b3abcc6"]
private def lit_tg70_ck : HwBytes :=
  fast_hex_chunks ["f9eb8d7fce5cd13d33d20c69b39b08a9e74bbbb16d199754e1cde5cc14f95474"]
private def lit_tg70_mk : HwBytes :=
  fast_hex_chunks ["0fbfefae754fb925d592836357e598559d6d1ed5c4c653489f0d3d1449017a16"]
private def lit_tg70_iv : HwBytes :=
  fast_hex_chunks ["f207c139199d0713abcadd348b92bfc61974dd50b8c7ae6aedf0d66db4ec6268"]
private def lit_tg70_fmac : HwBytes :=
  fast_hex_chunks ["7b008fb980d08a07274be6dbad1c4b2e583edc5b08b98e9010330822aa97faa2"]
private def lit_tg80_prk : HwBytes :=
  fast_hex_chunks ["bd71a278f6c4bfa80853fc5dd6564b234a377c840e8b87990239eea3e8060a86"]
private def lit_tg80_ck : HwBytes :=
  fast_hex_chunks ["a8230ee74d8af2992a76ba3dc0e2d3be1746a2e5842ae5642838578a327eba2d"]
private def lit_tg80_mk : HwBytes :=
  fast_hex_chunks ["a856d9e535622c5ed3ba54fcda9d4e1edba34dede5a10677a3e5bfd6d29f6e32"]
private def lit_tg80_iv : HwBytes :=
  fast_hex_chunks ["31bbdc419850c686adce97bf7d787977214f9d558def69648dee8a49ac28422d"]
private def lit_tg80_fmac : HwBytes :=
  fast_hex_chunks ["904c2bd7b70033ec956c22ef2ee7b58c91253c0450ef93df63050d5444f29681"]

private theorem eq_ikAPk : bs_ikAPk = lit_ikAPk := eq_ikAPub_lit
private theorem eq_ikBPk : bs_ikBPk = lit_ikBPk := eq_of_beq (by rfl_kernel)
private theorem eq_spkBPk : bs_spkBPk = lit_spkBPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekPk : bs_ekPk = lit_ekPk := eq_ekAPub_lit
private theorem eq_dhsAPk : bs_dhsAPk = lit_dhsAPk := eq_of_beq (by rfl_kernel)
private theorem eq_dh1 : bs_dh1 = lit_dh1 := by
  unfold bs_dh1; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dh2 : bs_dh2 = lit_dh2 := by
  unfold bs_dh2; rw [eq_ikBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dh3 : bs_dh3 = lit_dh3 := by
  unfold bs_dh3; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dhInit : bs_dhInit = lit_dhInit := by
  unfold bs_dhInit; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_pqPrk : bs_pqPrk = lit_pqPrk := by
  unfold bs_pqPrk bs_pqIkm bs_pqIkm1 bs_pqIkm2 bs_pqIkm3
  rw [eq_dh1, eq_dh2, eq_dh3]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysRk : bs_keysRk = lit_keysRk := by
  unfold bs_keysRk; rw [eq_pqPrk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysCk : bs_keysCk = lit_keysCk := by
  unfold bs_keysCk bs_keysC2; rw [eq_pqPrk, eq_keysRk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysPqr : bs_keysPqr = lit_keysPqr := by
  unfold bs_keysPqr bs_keysC3; rw [eq_pqPrk, eq_keysCk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Prk : bs_stA0Prk = lit_stA0Prk := by
  unfold bs_stA0Prk; rw [eq_keysRk, eq_dhInit]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Rk : bs_stA0Rk = lit_stA0Rk := by
  unfold bs_stA0Rk; rw [eq_stA0Prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Cks : bs_stA0Cks = lit_stA0Cks := by
  unfold bs_stA0Cks bs_stA0C2; rw [eq_stA0Prk, eq_stA0Rk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_salt1 : bs_salt1 = lit_salt1 := by
  unfold bs_salt1; rw [eq_keysPqr]; exact eq_of_beq (by rfl_kernel)
private theorem eq_seed1 : bs_seed1 = lit_seed1 := by
  unfold bs_seed1; rw [eq_stA0Cks]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA1Cks : bs_stA1Cks = lit_stA1Cks := by
  unfold bs_stA1Cks; rw [eq_stA0Cks]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_prk : trMsgKeysPrkBs bs_salt1 bs_seed1 = lit_tg40_prk := by
  unfold trMsgKeysPrkBs; rw [eq_salt1, eq_seed1]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_ck : trMsgKeysCkBs bs_salt1 bs_seed1 = lit_tg40_ck := by
  unfold trMsgKeysCkBs; rw [eq_tg40_prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_mk : trMsgKeysMkBs bs_salt1 bs_seed1 = lit_tg40_mk := by
  unfold trMsgKeysMkBs; rw [eq_tg40_prk, eq_tg40_ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_iv : trMsgKeysIvBs bs_salt1 bs_seed1 = lit_tg40_iv := by
  unfold trMsgKeysIvBs; rw [eq_tg40_prk, eq_tg40_mk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_ct1 : bs_ct1 = lit_ct1 := by
  unfold bs_ct1; rw [eq_tg40_ck, eq_tg40_iv]; exact eq_of_beq (by rfl_kernel)
private theorem eq_wire1 : bs_wire1 = lit_wire1 := eq_of_beq (by rfl_kernel)
private theorem eq_tg40_fmac :
    hmacSha256Fast lit_tg40_mk ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1)) =
      lit_tg40_fmac :=
  eq_of_beq (by rfl_kernel)

private theorem eq_n05Prk : bs_n05Prk = lit_n05Prk := by
  unfold bs_n05Prk bs_n05Ikm bs_n05Ikm1 bs_n05Ikm2 bs_n05Ikm3
  rw [eq_dh1, eq_dh2, eq_dh3]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Rk : bs_n05Rk = lit_n05Rk := by
  unfold bs_n05Rk; rw [eq_n05Prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Ck : bs_n05Ck = lit_n05Ck := by
  unfold bs_n05Ck bs_n05KeysC2; rw [eq_n05Prk, eq_n05Rk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Pqr : bs_n05Pqr = lit_n05Pqr := by
  unfold bs_n05Pqr bs_n05KeysC3; rw [eq_n05Prk, eq_n05Ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05ChPrk : bs_n05ChPrk = lit_n05ChPrk := by
  unfold bs_n05ChPrk; rw [eq_n05Rk, eq_dhInit]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05ChRk : bs_n05ChRk = lit_n05ChRk := by
  unfold bs_n05ChRk; rw [eq_n05ChPrk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Ch : bs_n05Ch = lit_n05Ch := by
  unfold bs_n05Ch bs_n05ChC2; rw [eq_n05ChPrk, eq_n05ChRk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Seed : bs_n05Seed = lit_n05Seed := by
  unfold bs_n05Seed; rw [eq_n05Ch]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Cks1 : bs_n05Cks1 = lit_n05Cks1 := by
  unfold bs_n05Cks1; rw [eq_n05Ch]; exact eq_of_beq (by rfl_kernel)
private theorem eq_n05Salt : bs_n05Salt = lit_n05Salt := by
  unfold bs_n05Salt; rw [eq_n05Pqr]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg70_prk : trMsgKeysPrkBs bs_salt1 bs_n05Seed = lit_tg70_prk := by
  unfold trMsgKeysPrkBs; rw [eq_salt1, eq_n05Seed]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg70_ck : trMsgKeysCkBs bs_salt1 bs_n05Seed = lit_tg70_ck := by
  unfold trMsgKeysCkBs; rw [eq_tg70_prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg70_mk : trMsgKeysMkBs bs_salt1 bs_n05Seed = lit_tg70_mk := by
  unfold trMsgKeysMkBs; rw [eq_tg70_prk, eq_tg70_ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg70_iv : trMsgKeysIvBs bs_salt1 bs_n05Seed = lit_tg70_iv := by
  unfold trMsgKeysIvBs; rw [eq_tg70_prk, eq_tg70_mk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg70_fmac :
    hmacSha256Fast lit_tg70_mk ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1)) =
      lit_tg70_fmac :=
  eq_of_beq (by rfl_kernel)
private theorem eq_tg80_prk : trMsgKeysPrkBs zeroSaltBytes bs_n05Seed = lit_tg80_prk := by
  unfold trMsgKeysPrkBs; rw [eq_n05Seed]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg80_ck : trMsgKeysCkBs zeroSaltBytes bs_n05Seed = lit_tg80_ck := by
  unfold trMsgKeysCkBs; rw [eq_tg80_prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg80_mk : trMsgKeysMkBs zeroSaltBytes bs_n05Seed = lit_tg80_mk := by
  unfold trMsgKeysMkBs; rw [eq_tg80_prk, eq_tg80_ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg80_iv : trMsgKeysIvBs zeroSaltBytes bs_n05Seed = lit_tg80_iv := by
  unfold trMsgKeysIvBs; rw [eq_tg80_prk, eq_tg80_mk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg80_fmac :
    hmacSha256Fast lit_tg80_mk ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1)) =
      lit_tg80_fmac :=
  eq_of_beq (by rfl_kernel)

private def macDisjointN05Bool : Bool :=
  forceListBV8 bs_serIkA fun serA =>
  forceListBV8 bs_serIkB fun serB =>
  forceListBV8 bs_n05Pqr fun pqr =>
  forceListBV8 bs_n05Seed fun seed =>
  forceListBV8 (spqrKeyBytes (spqrChainKeyFast pqr spqrA2BBytes spqrIdx1Bytes)) fun salt =>
  (computeTrMacFast zeroSaltBytes seed serA serB wire1_23209 != mac1_23209) &&
  (computeTrMacFast salt seed serA serB wire1_23209 != mac1_23209)

private def macDisjointN05LitBool : Bool :=
  (computeTrMacFastLocal zeroSaltBytes lit_n05Seed (bs_b5 ++ lit_ikAPk) (bs_b5 ++ lit_ikBPk)
    lit_wire1 != lit_mac1) &&
  (computeTrMacFastLocal lit_n05Salt lit_n05Seed (bs_b5 ++ lit_ikAPk) (bs_b5 ++ lit_ikBPk)
    lit_wire1 != lit_mac1)

private theorem cert_macDisjointN05_lit : macDisjointN05LitBool = true := by
  rfl_kernel

private theorem cert_macDisjointN05 : macDisjointN05Bool = true := by
  have hserA : bs_serIkA = bs_b5 ++ lit_ikAPk := by unfold bs_serIkA; rw [eq_ikAPk]
  have hserB : bs_serIkB = bs_b5 ++ lit_ikBPk := by unfold bs_serIkB; rw [eq_ikBPk]
  have hs : spqrKeyBytes (spqrChainKeyFast lit_n05Pqr spqrA2BBytes spqrIdx1Bytes) = lit_n05Salt := by
    rw [← eq_n05Pqr]; exact eq_n05Salt
  unfold macDisjointN05Bool
  simp only [forceListBV8_eq]
  rw [computeTrMacFast_eq_local, hserA, hserB, eq_n05Pqr, eq_n05Seed, hs,
      show wire1_23209 = bs_wire1 from rfl, eq_wire1, eq_mac1_lit]
  exact cert_macDisjointN05_lit

/-! ## 4. `masterN05` Candidate Table & `SafeMemoReal` Coverage -/

private abbrev mkAi (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := false, bytes := bs }
private abbrev mkPt (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := true, bytes := bs }
private abbrev mkNai (bs : HwBytes) : CandEntry :=
  { shapeTag := 0, ai := false, isPt := false, bytes := bs }

private def concatPrefixesBs : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixesBs ps s

private def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s => mkNai (p ++ concatPrefixesBs ps s) :: concatPrefixesCands ps s

private def secIkAPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Fast, bs_b0, bs_b0]
private def secIkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b0]
private def secSpkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b1]
private def secPqskBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b1, bs_b0]

private def trialGroupCands (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes) :
    List CandEntry :=
  let prk := trMsgKeysPrkBs bsSalt bsSeed
  let ck := trMsgKeysCkBs bsSalt bsSeed
  let mk := trMsgKeysMkBs bsSalt bsSeed
  let iv := trMsgKeysIvBs bsSalt bsSeed
  let fmac := hmacSha256Fast mk (bsA ++ (bsB ++ bsW))
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) (fmac.take 8),
   mkNai (ck ++ bs_wmk2), mkNai (mk ++ bs_wmk3),
   mkNai (bsB ++ bsW), mkNai (bsA ++ (bsB ++ bsW))]

private def trialGroupCandsFast (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes)
    (k : List CandEntry → List CandEntry) : List CandEntry :=
  forceListBV8 (hmacSha256Fast bsSalt bsSeed) fun prk =>
  forceListBV8 (hmacSha256Fast prk bs_wmk1) fun ck =>
  forceListBV8 (ck ++ bs_wmk2) fun c2 =>
  forceListBV8 (hmacSha256Fast prk c2) fun mk =>
  forceListBV8 (mk ++ bs_wmk3) fun c3 =>
  forceListBV8 (hmacSha256Fast prk c3) fun iv =>
  forceListBV8 (bsB ++ bsW) fun bw =>
  forceListBV8 (bsA ++ bw) fun abw =>
  forceListBV8 (hmacSha256Fast mk abw) fun fmac =>
  forceListBV8 (fmac.take 8) fun tmac =>
  k [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
     mkAi macBase fmac, mkAi (macBase + 1) tmac,
     mkNai c2, mkNai c3, mkNai bw, mkNai abw]

private theorem trialGroupCandsFast_eq (base macBase : Nat)
    (bsSalt bsSeed bsA bsB bsW : HwBytes) (k : List CandEntry → List CandEntry) :
    trialGroupCandsFast base macBase bsSalt bsSeed bsA bsB bsW k =
      k (trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW) := by
  unfold trialGroupCandsFast trialGroupCands trMsgKeysIvBs trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs
  simp only [forceListBV8_eq]

private def csLitsN05 : List CandEntry :=
  [mkNai zeroSaltBytes, mkNai discontinuityBytes, mkNai pqxdhLabelBytes,
   mkNai whisperRatchetBytes, mkNai localWhisperMessageKeysBytes,
   mkNai spqrA2BBytes, mkNai spqrB2ABytes, mkNai spqrIdx1Bytes,
   mkNai bs_pq1, mkNai bs_pq2, mkNai bs_pq3, mkNai bs_wr1, mkNai bs_wr2,
   mkNai bs_wmk1, mkNai bs_wmk2, mkNai bs_wmk3,
   mkNai n05DefaultRejKey, mkNai bs_ctN05, mkNai bs_wire1, mkNai bs_m1]

private def csRandsN05 : List CandEntry :=
  [mkAi 1 bs_ikASk, mkAi 2 bs_ikBSk, mkAi 3 bs_spkBSk, mkAi 4 bs_pqskB,
   mkAi 5 bs_ekSk, mkAi 6 bs_kyberEnt, mkAi 7 bs_dhsASk,
   mkAi 8 bs_coins1, mkPt 10 bs_pt1]

private def csSecretsN05 : List CandEntry :=
  concatPrefixesCands secIkAPrefixesBs bs_ikASk ++
  concatPrefixesCands secIkBPrefixesBs bs_ikBSk ++
  concatPrefixesCands secSpkBPrefixesBs bs_spkBSk ++
  concatPrefixesCands secPqskBPrefixesBs bs_pqskB

private def masterN05 : List CandEntry :=
  csLitsN05 ++ csRandsN05 ++ csSecretsN05 ++
  [mkAi 11 bs_ikAPk, mkAi 12 bs_ikBPk, mkAi 13 bs_spkBPk,
   mkAi 14 bs_ekPk, mkAi 15 bs_dhsAPk,
   mkNai bs_serIkA, mkNai bs_serIkB,
   mkAi 17 compKyberCt0, mkAi 18 compKyberSs0,
   mkAi 19 bs_dh1, mkAi 20 bs_dh2, mkAi 21 bs_dh3, mkAi 22 bs_dhInit,
   mkNai bs_pqIkm3, mkNai bs_pqIkm2, mkNai bs_pqIkm1, mkNai bs_pqIkm,
   mkAi 24 bs_pqPrk, mkAi 25 bs_keysRk, mkNai bs_keysC2, mkAi 26 bs_keysCk,
   mkNai bs_keysC3, mkAi 27 bs_keysPqr,
   mkAi 28 bs_stA0Prk, mkAi 29 bs_stA0Rk, mkNai bs_stA0C2, mkAi 30 bs_stA0Cks, mkNai bs_stA0Sid,
   mkAi 31 bs_seed1, mkAi 32 bs_stA1Cks, mkAi 33 bs_ct1,
   mkNai bs_n05Ikm3, mkNai bs_n05Ikm2, mkNai bs_n05Ikm1, mkNai bs_n05Ikm,
   mkAi 60 bs_n05Prk, mkAi 61 bs_n05Rk, mkNai bs_n05KeysC2, mkAi 62 bs_n05Ck,
   mkNai bs_n05KeysC3, mkAi 63 bs_n05Pqr,
   mkAi 64 bs_n05ChPrk, mkAi 65 bs_n05ChRk, mkNai bs_n05ChC2, mkAi 66 bs_n05Ch,
   mkAi 67 bs_n05Seed, mkAi 68 bs_n05Cks1] ++
  trialGroupCands 40 44 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 70 74 bs_salt1 bs_n05Seed bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 80 84 zeroSaltBytes bs_n05Seed bs_serIkA bs_serIkB bs_wire1

private def csLitsN05Fast : List CandEntry :=
  [mkNai zeroSaltBytes, mkNai discontinuityBytes, mkNai pqxdhLabelBytes,
   mkNai whisperRatchetBytes, mkNai localWhisperMessageKeysBytes,
   mkNai spqrA2BBytes, mkNai spqrB2ABytes, mkNai spqrIdx1Bytes,
   mkNai bs_pq1, mkNai bs_pq2, mkNai bs_pq3, mkNai bs_wr1, mkNai bs_wr2,
   mkNai bs_wmk1, mkNai bs_wmk2, mkNai bs_wmk3,
   mkNai n05DefaultRejKey, mkNai bs_ctN05, mkNai lit_wire1, mkNai (lit_wire1 ++ lit_mac1)]

private def masterN05Fast : List CandEntry :=
  let serIkA := bs_b5 ++ lit_ikAPk
  let serIkB := bs_b5 ++ lit_ikBPk
  let pqIkm3 := lit_dh3 ++ compKyberSs0
  let pqIkm2 := lit_dh2 ++ pqIkm3
  let pqIkm1 := lit_dh1 ++ pqIkm2
  let n05Ikm3 := lit_dh3 ++ n05DefaultRejKey
  let n05Ikm2 := lit_dh2 ++ n05Ikm3
  let n05Ikm1 := lit_dh1 ++ n05Ikm2
  csLitsN05Fast ++ csRandsN05 ++ csSecretsN05 ++
  [mkAi 11 lit_ikAPk, mkAi 12 lit_ikBPk, mkAi 13 lit_spkBPk,
   mkAi 14 lit_ekPk, mkAi 15 lit_dhsAPk,
   mkNai serIkA, mkNai serIkB,
   mkAi 17 compKyberCt0, mkAi 18 compKyberSs0,
   mkAi 19 lit_dh1, mkAi 20 lit_dh2, mkAi 21 lit_dh3, mkAi 22 lit_dhInit,
   mkNai pqIkm3, mkNai pqIkm2, mkNai pqIkm1, mkNai (discontinuityBytes ++ pqIkm1),
   mkAi 24 lit_pqPrk, mkAi 25 lit_keysRk, mkNai (lit_keysRk ++ bs_pq2), mkAi 26 lit_keysCk,
   mkNai (lit_keysCk ++ bs_pq3), mkAi 27 lit_keysPqr,
   mkAi 28 lit_stA0Prk, mkAi 29 lit_stA0Rk, mkNai (lit_stA0Rk ++ bs_wr2),
   mkAi 30 lit_stA0Cks, mkNai (lit_dhsAPk ++ lit_keysRk),
   mkAi 31 lit_seed1, mkAi 32 lit_stA1Cks, mkAi 33 lit_ct1,
   mkNai n05Ikm3, mkNai n05Ikm2, mkNai n05Ikm1, mkNai (discontinuityBytes ++ n05Ikm1),
   mkAi 60 lit_n05Prk, mkAi 61 lit_n05Rk, mkNai (lit_n05Rk ++ bs_pq2), mkAi 62 lit_n05Ck,
   mkNai (lit_n05Ck ++ bs_pq3), mkAi 63 lit_n05Pqr,
   mkAi 64 lit_n05ChPrk, mkAi 65 lit_n05ChRk, mkNai (lit_n05ChRk ++ bs_wr2), mkAi 66 lit_n05Ch,
   mkAi 67 lit_n05Seed, mkAi 68 lit_n05Cks1] ++
  [mkAi 40 lit_tg40_prk, mkAi 41 lit_tg40_ck, mkAi 42 lit_tg40_mk, mkAi 43 lit_tg40_iv,
   mkAi 44 lit_tg40_fmac, mkAi 45 (lit_tg40_fmac.take 8),
   mkNai (lit_tg40_ck ++ bs_wmk2), mkNai (lit_tg40_mk ++ bs_wmk3),
   mkNai (serIkB ++ lit_wire1), mkNai (serIkA ++ (serIkB ++ lit_wire1))] ++
  [mkAi 70 lit_tg70_prk, mkAi 71 lit_tg70_ck, mkAi 72 lit_tg70_mk, mkAi 73 lit_tg70_iv,
   mkAi 74 lit_tg70_fmac, mkAi 75 (lit_tg70_fmac.take 8),
   mkNai (lit_tg70_ck ++ bs_wmk2), mkNai (lit_tg70_mk ++ bs_wmk3),
   mkNai (serIkB ++ lit_wire1), mkNai (serIkA ++ (serIkB ++ lit_wire1))] ++
  [mkAi 80 lit_tg80_prk, mkAi 81 lit_tg80_ck, mkAi 82 lit_tg80_mk, mkAi 83 lit_tg80_iv,
   mkAi 84 lit_tg80_fmac, mkAi 85 (lit_tg80_fmac.take 8),
   mkNai (lit_tg80_ck ++ bs_wmk2), mkNai (lit_tg80_mk ++ bs_wmk3),
   mkNai (serIkB ++ lit_wire1), mkNai (serIkA ++ (serIkB ++ lit_wire1))]

private theorem masterN05Fast_eq : masterN05Fast = masterN05 := by
  have hserA : bs_serIkA = bs_b5 ++ lit_ikAPk := by unfold bs_serIkA; rw [eq_ikAPk]
  have hserB : bs_serIkB = bs_b5 ++ lit_ikBPk := by unfold bs_serIkB; rw [eq_ikBPk]
  have hikm3 : bs_pqIkm3 = lit_dh3 ++ compKyberSs0 := by unfold bs_pqIkm3; rw [eq_dh3]
  have hikm2 : bs_pqIkm2 = lit_dh2 ++ (lit_dh3 ++ compKyberSs0) := by
    unfold bs_pqIkm2; rw [eq_dh2, hikm3]
  have hikm1 : bs_pqIkm1 = lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0)) := by
    unfold bs_pqIkm1; rw [eq_dh1, hikm2]
  have hikm : bs_pqIkm = discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0))) := by
    unfold bs_pqIkm; rw [hikm1]
  have hn3 : bs_n05Ikm3 = lit_dh3 ++ n05DefaultRejKey := by unfold bs_n05Ikm3; rw [eq_dh3]
  have hn2 : bs_n05Ikm2 = lit_dh2 ++ (lit_dh3 ++ n05DefaultRejKey) := by
    unfold bs_n05Ikm2; rw [eq_dh2, hn3]
  have hn1 : bs_n05Ikm1 = lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ n05DefaultRejKey)) := by
    unfold bs_n05Ikm1; rw [eq_dh1, hn2]
  have hn : bs_n05Ikm = discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ n05DefaultRejKey))) := by
    unfold bs_n05Ikm; rw [hn1]
  have hkc2 : bs_keysC2 = lit_keysRk ++ bs_pq2 := by unfold bs_keysC2; rw [eq_keysRk]
  have hkc3 : bs_keysC3 = lit_keysCk ++ bs_pq3 := by unfold bs_keysC3; rw [eq_keysCk]
  have hac2 : bs_stA0C2 = lit_stA0Rk ++ bs_wr2 := by unfold bs_stA0C2; rw [eq_stA0Rk]
  have hasid : bs_stA0Sid = lit_dhsAPk ++ lit_keysRk := by unfold bs_stA0Sid; rw [eq_dhsAPk, eq_keysRk]
  have hm1 : bs_m1 = lit_wire1 ++ lit_mac1 := by
    unfold bs_m1; rw [show wire1_23209 = bs_wire1 from rfl, eq_wire1, eq_mac1_lit]
  have hcsLits : csLitsN05Fast = csLitsN05 := by
    unfold csLitsN05Fast csLitsN05; rw [eq_wire1, hm1]
  have hnkc2 : bs_n05KeysC2 = lit_n05Rk ++ bs_pq2 := by unfold bs_n05KeysC2; rw [eq_n05Rk]
  have hnkc3 : bs_n05KeysC3 = lit_n05Ck ++ bs_pq3 := by unfold bs_n05KeysC3; rw [eq_n05Ck]
  have hnch2 : bs_n05ChC2 = lit_n05ChRk ++ bs_wr2 := by unfold bs_n05ChC2; rw [eq_n05ChRk]
  have htg40 : trialGroupCands 40 44 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      [mkAi 40 lit_tg40_prk, mkAi 41 lit_tg40_ck, mkAi 42 lit_tg40_mk, mkAi 43 lit_tg40_iv,
       mkAi 44 lit_tg40_fmac, mkAi 45 (lit_tg40_fmac.take 8),
       mkNai (lit_tg40_ck ++ bs_wmk2), mkNai (lit_tg40_mk ++ bs_wmk3),
       mkNai ((bs_b5 ++ lit_ikBPk) ++ lit_wire1),
       mkNai ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1))] := by
    dsimp only [trialGroupCands]
    rw [eq_tg40_prk, eq_tg40_ck, eq_tg40_mk, eq_tg40_iv, hserA, hserB, eq_wire1, eq_tg40_fmac]
  have htg70 : trialGroupCands 70 74 bs_salt1 bs_n05Seed bs_serIkA bs_serIkB bs_wire1 =
      [mkAi 70 lit_tg70_prk, mkAi 71 lit_tg70_ck, mkAi 72 lit_tg70_mk, mkAi 73 lit_tg70_iv,
       mkAi 74 lit_tg70_fmac, mkAi 75 (lit_tg70_fmac.take 8),
       mkNai (lit_tg70_ck ++ bs_wmk2), mkNai (lit_tg70_mk ++ bs_wmk3),
       mkNai ((bs_b5 ++ lit_ikBPk) ++ lit_wire1),
       mkNai ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1))] := by
    dsimp only [trialGroupCands]
    rw [eq_tg70_prk, eq_tg70_ck, eq_tg70_mk, eq_tg70_iv, hserA, hserB, eq_wire1, eq_tg70_fmac]
  have htg80 : trialGroupCands 80 84 zeroSaltBytes bs_n05Seed bs_serIkA bs_serIkB bs_wire1 =
      [mkAi 80 lit_tg80_prk, mkAi 81 lit_tg80_ck, mkAi 82 lit_tg80_mk, mkAi 83 lit_tg80_iv,
       mkAi 84 lit_tg80_fmac, mkAi 85 (lit_tg80_fmac.take 8),
       mkNai (lit_tg80_ck ++ bs_wmk2), mkNai (lit_tg80_mk ++ bs_wmk3),
       mkNai ((bs_b5 ++ lit_ikBPk) ++ lit_wire1),
       mkNai ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1))] := by
    dsimp only [trialGroupCands]
    rw [eq_tg80_prk, eq_tg80_ck, eq_tg80_mk, eq_tg80_iv, hserA, hserB, eq_wire1, eq_tg80_fmac]
  unfold masterN05Fast masterN05
  rw [hcsLits, htg40, htg70, htg80,
      eq_ikAPk, eq_ikBPk, eq_spkBPk, eq_ekPk, eq_dhsAPk, hserA, hserB,
      eq_dh1, eq_dh2, eq_dh3, eq_dhInit, hikm3, hikm2, hikm1, hikm,
      eq_pqPrk, eq_keysRk, hkc2, eq_keysCk, hkc3, eq_keysPqr,
      eq_stA0Prk, eq_stA0Rk, hac2, eq_stA0Cks, hasid, eq_seed1, eq_stA1Cks, eq_ct1,
      hn3, hn2, hn1, hn,
      eq_n05Prk, eq_n05Rk, hnkc2, eq_n05Ck, hnkc3, eq_n05Pqr,
      eq_n05ChPrk, eq_n05ChRk, hnch2, eq_n05Ch, eq_n05Seed, eq_n05Cks1]

private theorem cert_masterCandOkN05Fast : masterCandOk masterN05Fast = true := by
  rfl_kernel

private theorem masterCandOk_masterN05 : masterCandOk masterN05 = true := by
  rw [← masterN05Fast_eq]
  exact cert_masterCandOkN05Fast

private theorem hmacSha256Fast_len32 (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

private theorem cert_lengths_n05 :
    (bs_ikASk.length == 32) && (bs_ikBSk.length == 32) && (bs_spkBSk.length == 32) &&
    (bs_ekSk.length == 32) && (bs_kyberEnt.length == 32) && (bs_dhsASk.length == 32) &&
    (compKyberPk.length == 1568) = true := by
  rfl_kernel

attribute [local irreducible]
  x25519PubBytesFast x25519DhBytesFast hmacSha256Fast aesCbcEncryptFast
  spqrChainKeyFast spqrInitFast

private noncomputable def trialGroupTagTerm (salt seed a b w : DY.Bytes) (off : Nat) : DY.Bytes :=
  let prk := DY.KdfExtract.kdfExtract salt seed
  let ck := DY.KdfExtract.kdfExtract prk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))
  let mk := DY.KdfExtract.kdfExtract prk
    (DY.Concat.concat ck (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))
  let iv := DY.KdfExtract.kdfExtract prk
    (DY.Concat.concat mk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)))
  let fmac := DY.KdfExtract.kdfExtract mk (DY.Concat.concat a (DY.Concat.concat b w))
  match off with
  | 0 => prk
  | 1 => ck
  | 2 => mk
  | 3 => iv
  | 4 => fmac
  | _ => DY.Trunc.trunc8 fmac

private noncomputable def n05TagTerm (tag : Nat) : DY.Bytes :=
  let dh1 := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32)
  let dh2 := DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32)
  let dh3 := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)
  let kemSs := (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2
  let dhInit := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)
  let stA0Prk := DY.KdfExtract.kdfExtract o1Pure.keys.rk dhInit
  let seed1 := (kdfCk stA0Pure.cks).2
  let n05ChPrk := DY.KdfExtract.kdfExtract keysN05.rk dhInit
  let n05ChRk := DY.KdfExtract.kdfExtract n05ChPrk
    (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  if tag = 1 then tRnd 0 32
  else if tag = 2 then tRnd 5 32
  else if tag = 3 then tRnd 10 32
  else if tag = 4 then tRnd 16 64
  else if tag = 5 then tRnd 22 32
  else if tag = 6 then tRnd 23 32
  else if tag = 7 then tRnd 24 32
  else if tag = 8 then tRnd 32 64
  else if tag = 10 then tRnd 31 32
  else if tag = 11 then dhPk (tRnd 0 32)
  else if tag = 12 then dhPk (tRnd 5 32)
  else if tag = 13 then dhPk (tRnd 10 32)
  else if tag = 14 then dhPk (tRnd 22 32)
  else if tag = 15 then dhPk (tRnd 24 32)
  else if tag = 17 then o1Pure.ct
  else if tag = 18 then kemSs
  else if tag = 19 then dh1
  else if tag = 20 then dh2
  else if tag = 21 then dh3
  else if tag = 22 then dhInit
  else if tag = 24 then hmac zeroSalt (pqxdhIkm dh1 dh2 dh3 none kemSs)
  else if tag = 25 then o1Pure.keys.rk
  else if tag = 26 then o1Pure.keys.ck
  else if tag = 27 then o1Pure.keys.pqr
  else if tag = 28 then stA0Prk
  else if tag = 29 then stA0Pure.rk
  else if tag = 30 then stA0Pure.cks
  else if tag = 31 then seed1
  else if tag = 32 then (stA1Pure 64).cks
  else if tag = 33 then (encSig1Pure 64).2.ciphertext
  else if 40 ≤ tag ∧ tag < 46 then
    trialGroupTagTerm key0Pure seed1 stA0Pure.myIk stA0Pure.peerIk
      (encSig1Pure 64).2.wire (tag - 40)
  else if tag = 60 then hmac zeroSalt (pqxdhIkm dh1 dh2 dh3 none rejN05)
  else if tag = 61 then keysN05.rk
  else if tag = 62 then keysN05.ck
  else if tag = 63 then keysN05.pqr
  else if tag = 64 then n05ChPrk
  else if tag = 65 then n05ChRk
  else if tag = 66 then chN05
  else if tag = 67 then seedN05
  else if tag = 68 then cks1N05
  else if 70 ≤ tag ∧ tag < 76 then
    trialGroupTagTerm key0Pure seedN05 stA0Pure.myIk stA0Pure.peerIk
      (encSig1Pure 64).2.wire (tag - 70)
  else if 80 ≤ tag ∧ tag < 86 then
    trialGroupTagTerm DY.Spqr.zeroKey seedN05 stA0Pure.myIk stA0Pure.peerIk
      (encSig1Pure 64).2.wire (tag - 80)
  else DY.Spqr.zeroKey

private noncomputable def n05ShapeFn (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (tag : Nat) : DY.Bytes :=
  (gamma' interp S gClean23209 (n05TagTerm tag)).shape

/-! ### Comparse & `TRState` `SafeMemoReal` Helpers -/

private theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

private theorem bool_serialize_eq (b : Bool) :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
      [DY.Literal.literalToBytes (if b then ⟨#[1]⟩ else ⟨#[0]⟩)] := by
  obtain ⟨ba, _, rfl, hser⟩ := bool_serialize_singleton_head b
  exact hser

private theorem safeMemoReal_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} (h : ba.size < 8) :
    SafeMemoReal interp S g pts shapeFn master (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes] at hx
  dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inl ⟨assumedInjective_lit ba, Or.inl ?_⟩)
  change (ofByteArray ba).length < 8
  unfold ofByteArray
  rw [List.length_map, Array.length_toList]
  exact h

private theorem safeMemoReal_litOf_short {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bs : HwBytes} (h : bs.length < 8) :
    SafeMemoReal interp S g pts shapeFn master (litOf bs) := by
  intro x hx
  rw [gamma'_litOf] at hx
  dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  exact Or.inr (Or.inl ⟨assumedInjective_litOf bs, Or.inl h⟩)

private theorem safeMemoReal_bool_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
      SafeMemoReal interp S g pts shapeFn master u := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser]
  intro u hu
  rcases List.mem_singleton.mp hu with rfl
  exact safeMemoReal_lit_short (by omega)

private theorem safeMemoReal_slowNat_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry} :
    ∀ (n : Nat) (u : DY.Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      SafeMemoReal interp S g pts shapeFn master u
  | 0, u, hu => by
    rw [slowNat_serialize_zero] at hu
    exact safeMemoReal_bool_serialize false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ] at hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact safeMemoReal_bool_serialize true u h1
    · exact safeMemoReal_slowNat_serialize n u h2

private theorem safeMemoReal_slowString_party {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize p,
      SafeMemoReal interp S g pts shapeFn master u := by
  intro u hu
  rw [slowString_serialize_eq] at hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact safeMemoReal_slowNat_serialize p.utf8ByteSize u h1
  · rcases List.mem_singleton.mp h2 with rfl
    rcases hp with rfl | rfl
    · exact safeMemoReal_lit_short (by rw [alice_utf8_sizes.2]; decide)
    · exact safeMemoReal_lit_short (by rw [bob_utf8_sizes.2]; decide)

private theorem safeMemoReal_uint32_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x,
      SafeMemoReal interp S g pts shapeFn master u := by
  obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton x
  rw [hser]
  intro u hu
  rcases List.mem_singleton.mp hu with rfl
  exact safeMemoReal_lit_short (by omega)

private theorem memo_concat_cases_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes}
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧
      x.2.2 = (gamma' interp S g (DY.Concat.concat a b)).bytes) ∨
    x ∈ (gamma' interp S g a).memo ∨ x ∈ (gamma' interp S g b).memo := by
  rw [gamma'_concat] at hx ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx ⊢
  rcases List.mem_cons.mp hx with rfl | hrest
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases List.mem_append.mp hrest with ha | hb
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb)

private theorem safeMemoReal_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ u ∈ ps, SafeMemoReal interp S g pts shapeFn master u)
    (hs_sm : SafeMemoReal interp S g pts shapeFn master s)
    (hs_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s) :
    SafeMemoReal interp S g pts shapeFn master (_root_.Comparse.concatPrefixes ps s) ∧
      ([0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)) := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ⟨hs_sm, hs_sfx⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨htl_sm, pfx, htl_sfx⟩ := ih (fun u hu => hps u (List.mem_cons_of_mem _ hu))
    have hsfx : [0x01#8, 0x00#8] <:+
        gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) :=
      ⟨gamma interp S g p ++ pfx, by rw [gamma_concat, List.append_assoc, htl_sfx]⟩
    refine ⟨fun x hx => ?_, hsfx⟩
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxp | hxtl
    · exact Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr (by rw [hx2]; exact hsfx)⟩)
    · exact hps p List.mem_cons_self x hxp
    · exact htl_sm x hxtl

private theorem slowNat_pos_split :
    ∀ k : Nat,
      ∃ mid : List DY.Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize (k + 1) =
          mid ++ [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
  | 0 => ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero,
      bool_serialize_eq true, bool_serialize_eq false]; rfl⟩
  | k + 1 => by
    obtain ⟨mid, hmid⟩ := slowNat_pos_split k
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, hmid, List.append_assoc]⟩

private theorem safeMemoReal_recvTail {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemoReal interp S g pts shapeFn master (recvTailTerm c) ∧
      ([0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c)) := by
  have hemp : (_root_.Comparse.BytesLike.empty : DY.Bytes) =
      DY.Literal.literalToBytes ByteArray.empty := rfl
  obtain ⟨k, hk_rIdx⟩ : ∃ k, c.rIdx = k + 1 := ⟨c.rIdx - 1, by omega⟩
  obtain ⟨mid, hr_eq0⟩ := slowNat_pos_split k
  have hr_eq : (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx =
      mid ++ [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩] := by
    rw [hk_rIdx]; exact hr_eq0
  let s0 : DY.Bytes := DY.Concat.concat (DY.Literal.literalToBytes ⟨#[0]⟩)
    (DY.Literal.literalToBytes ByteArray.empty)
  let s1 : DY.Bytes := DY.Concat.concat (DY.Literal.literalToBytes ⟨#[1]⟩) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat]
    unfold gamma; rw [gamma'_literalToBytes, gamma'_literalToBytes]; rfl
  have hs0_sm : SafeMemoReal interp S g pts shapeFn master s0 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2]; change (gamma interp S g s0).length < 8; rw [hs0_g]; decide
    · exact safeMemoReal_lit_short (ba := ⟨#[0]⟩) (by decide) x hxa
    · exact safeMemoReal_lit_short (ba := ByteArray.empty) (by decide) x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]; rw [gamma_concat, hs0_g]; unfold gamma; rw [gamma'_literalToBytes]; rfl
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : SafeMemoReal interp S g pts shapeFn master s1 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · exact Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr (by rw [hx2]; exact hs1_sfx)⟩)
    · exact safeMemoReal_lit_short (ba := ⟨#[1]⟩) (by decide) x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize
          c.index ++ mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0, hemp]
  rw [htail_eq]
  refine safeMemoReal_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact safeMemoReal_uint32_serialize c.index u hu32
  · exact safeMemoReal_slowNat_serialize c.rIdx u (by rw [hr_eq]; exact List.mem_append_left _ hmid_u)

private theorem safeMemoReal_trState_of_dr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal interp S g pts shapeFn master ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal interp S g pts shapeFn master u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal interp S g pts shapeFn master c.ratchetKey ∧
      SafeMemoReal interp S g pts shapeFn master c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemoReal interp S g pts shapeFn master (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hrecv_eq, hlast]
  obtain ⟨htail_sm, pfx_tail, htail_sfx⟩ :=
    safeMemoReal_recvTail (interp := interp) (S := S) (g := g) (pts := pts)
      (shapeFn := shapeFn) (master := master) hrIdx
  have hck_sm : SafeMemoReal interp S g pts shapeFn master cLast.chainKey :=
    (hrecv cLast (List.mem_of_getLast? hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm : SafeMemoReal interp S g pts shapeFn master u := by
      unfold trStateProxyRoots at hu
      rw [hanchor, hpart] at hu; dsimp only at hu
      have hpeer : ls.state.peer = ls₀.state.peer := congrArg (·.peer) hdr
      have hmyIk : ls.state.myIk = ls₀.state.myIk := congrArg (·.myIk) hdr
      have hpeerIk : ls.state.peerIk = ls₀.state.peerIk := congrArg (·.peerIk) hdr
      have hrk : ls.state.rk = ls₀.state.rk := congrArg (·.rk) hdr
      have hdhs : ls.state.dhs = ls₀.state.dhs := congrArg (·.dhs) hdr
      have hcks : ls.state.cks = ls₀.state.cks := congrArg (·.cks) hdr
      have hsid : ls.state.sid = ls₀.state.sid := congrArg (·.sid) hdr
      rw [hpeer, hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hrecv_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact safeMemoReal_bool_serialize true u h1
      · exact safeMemoReal_bool_serialize false u h2
      · exact safeMemoReal_slowString_party hp_party u h3
      · exact safeMemoReal_slowString_party hp_peer u h4
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact safeMemoReal_uint32_serialize ls.state.ns u h6
      · exact safeMemoReal_uint32_serialize ls.state.pn u h7
      · subst h8; exact hcore _ (by simp)
      · exact safeMemoReal_slowNat_serialize ls.state.rIdx u h9
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact hspqr
        · exact safeMemoReal_lit_short (ba := ByteArray.empty) (by decide)
        · exact hck_sm
        · exact htail_sm
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact (hrecv c hc_mem).1
        · exact (hrecv c hc_mem).2
        · exact safeMemoReal_uint32_serialize c.index u hidx
        · exact safeMemoReal_slowNat_serialize c.rIdx u hridx
    exact hu_sm x hmx
  · rw [hanchor] at hsp; dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

/-! ### `SafeAndBytes` Combinators on `masterN05` -/

private def SafeAndBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (bs : HwBytes) (t : DY.Bytes) : Prop :=
  gamma interp S gClean23209 t = bs ∧
  SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 t

private theorem mem_csLitsN05 {c : CandEntry} (h : c ∈ csLitsN05) : c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))

private theorem mem_csRandsN05 {c : CandEntry} (h : c ∈ csRandsN05) : c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))

private theorem mem_csSecretsN05 {c : CandEntry} (h : c ∈ csSecretsN05) : c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

private theorem mem_csBodyN05 {c : CandEntry} (h : c ∈
    [mkAi 11 bs_ikAPk, mkAi 12 bs_ikBPk, mkAi 13 bs_spkBPk,
     mkAi 14 bs_ekPk, mkAi 15 bs_dhsAPk,
     mkNai bs_serIkA, mkNai bs_serIkB,
     mkAi 17 compKyberCt0, mkAi 18 compKyberSs0,
     mkAi 19 bs_dh1, mkAi 20 bs_dh2, mkAi 21 bs_dh3, mkAi 22 bs_dhInit,
     mkNai bs_pqIkm3, mkNai bs_pqIkm2, mkNai bs_pqIkm1, mkNai bs_pqIkm,
     mkAi 24 bs_pqPrk, mkAi 25 bs_keysRk, mkNai bs_keysC2, mkAi 26 bs_keysCk,
     mkNai bs_keysC3, mkAi 27 bs_keysPqr,
     mkAi 28 bs_stA0Prk, mkAi 29 bs_stA0Rk, mkNai bs_stA0C2, mkAi 30 bs_stA0Cks, mkNai bs_stA0Sid,
     mkAi 31 bs_seed1, mkAi 32 bs_stA1Cks, mkAi 33 bs_ct1,
     mkNai bs_n05Ikm3, mkNai bs_n05Ikm2, mkNai bs_n05Ikm1, mkNai bs_n05Ikm,
     mkAi 60 bs_n05Prk, mkAi 61 bs_n05Rk, mkNai bs_n05KeysC2, mkAi 62 bs_n05Ck,
     mkNai bs_n05KeysC3, mkAi 63 bs_n05Pqr,
     mkAi 64 bs_n05ChPrk, mkAi 65 bs_n05ChRk, mkNai bs_n05ChC2, mkAi 66 bs_n05Ch,
     mkAi 67 bs_n05Seed, mkAi 68 bs_n05Cks1]) : c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_tg40 (c : CandEntry)
    (h : c ∈ trialGroupCands 40 44 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1) :
    c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_tg70 (c : CandEntry)
    (h : c ∈ trialGroupCands 70 74 bs_salt1 bs_n05Seed bs_serIkA bs_serIkB bs_wire1) :
    c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_tg80 (c : CandEntry)
    (h : c ∈ trialGroupCands 80 84 zeroSaltBytes bs_n05Seed bs_serIkA bs_serIkB bs_wire1) :
    c ∈ masterN05 := by
  unfold masterN05
  exact List.mem_append_right _ h

private theorem sab_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0)
    (hγ : gamma interp S gClean23209 (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → n05TagTerm tag = randTerm ts sz)
    (hpt : isPt = true → randTerm ts sz ∈ pts)
    (hmem : ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ masterN05) :
    SafeAndBytes interp S pts bs (randTerm ts sz) := by
  refine ⟨hγ, fun x hx => ?_⟩
  rw [gamma'_randTerm_nz interp S gClean23209 hsz] at hx
  dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  have hσ : gClean23209.σ ts sz = bs := by
    rw [← gamma_randTerm_nz interp S gClean23209 hsz, hγ]
  refine Or.inr (Or.inr ⟨_, hmem, ⟨hσ.symm, fun _ => rfl, ?_, hpt⟩⟩)
  intro hnz; unfold n05ShapeFn; rw [hsh hnz, gamma'_randTerm_nz interp S gClean23209 hsz]; rfl

private theorem sab_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {ba : ByteArray} {bs : HwBytes}
    (h : ba.size < 8) (hob : ofByteArray ba = bs) :
    SafeAndBytes interp S pts bs (DY.Literal.literalToBytes ba) :=
  ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, safeMemoReal_lit_short h⟩

private theorem sab_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {ba : ByteArray} {bs : HwBytes}
    (hob : ofByteArray ba = bs) (hmem : mkNai bs ∈ masterN05) :
    SafeAndBytes interp S pts bs (DY.Literal.literalToBytes ba) := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, fun x hx => ?_⟩
  rw [gamma'_literalToBytes] at hx; dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inr ⟨mkNai bs, hmem, ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
  intro h; dsimp only at h; rw [assumedInjective_lit ba] at h; cases h

private theorem sab_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) {bsA bsB : HwBytes} {a b : DY.Bytes}
    (ha : SafeAndBytes interp S pts bsA a) (hb : SafeAndBytes interp S pts bsB b)
    (hmem : mkNai bsOut ∈ masterN05) (hout : bsA ++ bsB = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (DY.Concat.concat a b) := by
  have hγ : gamma interp S gClean23209 (DY.Concat.concat a b) = bsOut := by
    rw [gamma_concat, ha.1, hb.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
  · refine Or.inr (Or.inr ⟨mkNai bsOut, hmem, ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    · rw [hx2]; exact hγ.symm
    · intro h; rw [hx1, ai_concat_eq] at h; cases h
  · exact ha.2 x hxa
  · exact hb.2 x hxb

private theorem sab_concatPrefixes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {psBs : List HwBytes} {ps : List DY.Bytes} {bsS : HwBytes} {s : DY.Bytes}
    (hall : List.Forall₂ (SafeAndBytes interp S pts) psBs ps)
    (hs : SafeAndBytes interp S pts bsS s)
    (hsub : ∀ c ∈ concatPrefixesCands psBs bsS, c ∈ masterN05) :
    SafeAndBytes interp S pts (concatPrefixesBs psBs bsS) (_root_.Comparse.concatPrefixes ps s) := by
  induction hall with
  | nil => rw [concatPrefixes_nil]; exact hs
  | @cons p _ ps _ hp _ ih =>
    rw [concatPrefixes_cons]
    exact sab_concat (p ++ concatPrefixesBs ps bsS) hp
      (ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)))
      (hsub _ List.mem_cons_self)

private theorem sab_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsSk : HwBytes} {sk : DY.Bytes}
    (hsk : SafeAndBytes interp S pts bsSk sk) (hlen : bsSk.length = 32)
    (hsh : tag ≠ 0 → (gamma' interp S gClean23209 (dhPk sk)).shape = n05ShapeFn interp S tag)
    (hmem : mkAi tag bsOut ∈ masterN05) (hout : x25519PubBytesFast bsSk = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (dhPk sk) := by
  have hsk32 : (gamma interp S gClean23209 sk).length = 32 := by rw [hsk.1]; exact hlen
  have hpk := gamma'_dhPk_real S gClean23209 hReal hsk32
  have hγ : gamma interp S gClean23209 (dhPk sk) = bsOut := by
    rw [gamma_dhPk_real S gClean23209 hReal hsk32, hsk.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hpk] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hx_sk
  · exact Or.inr (Or.inr ⟨mkAi tag bsOut, hmem,
      ⟨by change bsOut = x25519PubBytesFast (gamma interp S gClean23209 sk); rw [hsk.1, hout],
       fun _ => rfl, fun hnz => by have := hsh hnz; rw [hpk] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hsk.2 x hx_sk

private theorem sab_agree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    {tag : Nat} {bs1 bs2 bsPk1 bsPk2 : HwBytes} {sk1 sk2 : DY.Bytes}
    (hsk1 : SafeAndBytes interp S pts bs1 sk1) (hsk2 : SafeAndBytes interp S pts bs2 sk2)
    (hpk1 : SafeAndBytes interp S pts bsPk1 (dhPk sk1))
    (hpk2 : SafeAndBytes interp S pts bsPk2 (dhPk sk2))
    (hlen1 : bs1.length = 32) (hlen2 : bs2.length = 32)
    (hsh : tag ≠ 0 →
      (gamma' interp S gClean23209 (agree (dhPk sk2) sk1)).shape = n05ShapeFn interp S tag)
    (hmem : mkAi tag bsOut ∈ masterN05) (hout : x25519DhBytesFast bs1 bsPk2 = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (agree (dhPk sk2) sk1) := by
  have hsk1_32 : (gamma interp S gClean23209 sk1).length = 32 := by rw [hsk1.1]; exact hlen1
  have hsk2_32 : (gamma interp S gClean23209 sk2).length = 32 := by rw [hsk2.1]; exact hlen2
  have hpk2_eq : x25519PubBytesFast bs2 = bsPk2 := by
    rw [← hsk2.1, ← gamma_dhPk_real S gClean23209 hReal hsk2_32, hpk2.1]
  have hγ_ag := gamma_agree_dhPk_real S gClean23209 hc hReal hsk1_32 hsk2_32
  rw [hsk1.1, hsk2.1, hpk2_eq, hout] at hγ_ag
  refine ⟨hγ_ag, fun x hx => ?_⟩
  set u := agree (dhPk sk2) sk1
  have hnorm : DY.X25519.normalizeX25519Key (dhPk sk2) = dhPk sk2 := x25519Key_dhPk_eq sk2
  have hu_eq : u =
      if sk1 ≤ sk2 then
        ({ pk := dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]; unfold DY.X25519.agree; rw [hnorm]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF =
        some ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes) :=
      DY.BytesView.view_pack ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    rw [hview]; rfl
  have hpk1_len : (gamma interp S gClean23209 (dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S gClean23209 hReal hsk1_32, x25519PubBytesFast_length]
  have hpk2_len : (gamma interp S gClean23209 (dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S gClean23209 hReal hsk2_32, x25519PubBytesFast_length]
  by_cases hord : sk1 ≤ sk2
  · have hu1 : u = ({ pk := dhPk sk2, sk := sk1 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S gClean23209 hReal hpk2_len hsk1_32
    rw [← hu1] at hdh
    have hbytes_u : (gamma' interp S gClean23209 u).bytes = bsOut := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk2 | hx_sk1
    · exact Or.inr (Or.inr ⟨_, hmem,
        ⟨hbytes_u.symm, fun _ => rfl,
         fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk2.2 x hx_pk2
    · exact hsk1.2 x hx_sk1
  · have hu2 : u = ({ pk := dhPk sk1, sk := sk2 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S gClean23209 hReal hpk1_len hsk2_32
    rw [← hu2] at hdh
    have hbytes_u : (gamma' interp S gClean23209 u).bytes = bsOut := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk1 | hx_sk2
    · exact Or.inr (Or.inr ⟨_, hmem,
        ⟨hbytes_u.symm, fun _ => rfl,
         fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk1.2 x hx_pk1
    · exact hsk2.2 x hx_sk2

private theorem sab_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsS bsI : HwBytes} {salt ikm : DY.Bytes}
    (hs : SafeAndBytes interp S pts bsS salt) (hi : SafeAndBytes interp S pts bsI ikm)
    (hsh : tag ≠ 0 →
      (gamma' interp S gClean23209 (DY.KdfExtract.kdfExtract salt ikm)).shape =
        n05ShapeFn interp S tag)
    (hmem : mkAi tag bsOut ∈ masterN05) (hout : hmacSha256Fast bsS bsI = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (DY.KdfExtract.kdfExtract salt ikm) := by
  have hk := gamma'_kdfExtract_real S gClean23209 hReal salt ikm
  have hγ : gamma interp S gClean23209 (DY.KdfExtract.kdfExtract salt ikm) = bsOut := by
    unfold gamma; rw [hk]; dsimp only [node]; rw [← gamma, ← gamma, hs.1, hi.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hk] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxs | hxi
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut = hmacSha256Fast (gamma interp S gClean23209 salt)
            (gamma interp S gClean23209 ikm); rw [hs.1, hi.1, hout],
       fun _ => rfl, fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hs.2 x hxs
  · exact hi.2 x hxi

private theorem sab_symEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsK bsIv bsM : HwBytes} {k iv m : DY.Bytes}
    (hk : SafeAndBytes interp S pts bsK k) (hiv : SafeAndBytes interp S pts bsIv iv)
    (hm : SafeAndBytes interp S pts bsM m)
    (hk32 : bsK.length = 32) (hiv16 : 16 ≤ bsIv.length)
    (hsh : tag ≠ 0 →
      (gamma' interp S gClean23209 (DY.SymEnc.symEnc k iv m)).shape = n05ShapeFn interp S tag)
    (hmem : mkAi tag bsOut ∈ masterN05) (hout : aesCbcEncryptFast bsK bsIv bsM = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (DY.SymEnc.symEnc k iv m) := by
  have hk_len : (gamma interp S gClean23209 k).length = 32 := by rw [hk.1]; exact hk32
  have hiv_len : 16 ≤ (gamma interp S gClean23209 iv).length := by rw [hiv.1]; exact hiv16
  have hse := gamma'_symEnc_real (m := m) S gClean23209 hReal hk_len hiv_len
  have hγ : gamma interp S gClean23209 (DY.SymEnc.symEnc k iv m) = bsOut := by
    rw [gamma_symEnc_real (m := m) S gClean23209 hReal hk_len hiv_len, hk.1, hiv.1, hm.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hse] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxk | hxiv | hxm
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut = aesCbcEncryptFast (gamma interp S gClean23209 k)
            (gamma interp S gClean23209 iv) (gamma interp S gClean23209 m)
          rw [hk.1, hiv.1, hm.1, hout],
       fun _ => rfl, fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hk.2 x hxk
  · exact hiv.2 x hxiv
  · exact hm.2 x hxm

private theorem sab_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (bsOut : HwBytes) {tag : Nat} {bsA : HwBytes} {a : DY.Bytes}
    (ha : SafeAndBytes interp S pts bsA a)
    (hsh : tag ≠ 0 →
      (gamma' interp S gClean23209 (DY.Trunc.trunc8 a)).shape = n05ShapeFn interp S tag)
    (hmem : mkAi tag bsOut ∈ masterN05) (hout : bsA.take 8 = bsOut := by rfl) :
    SafeAndBytes interp S pts bsOut (DY.Trunc.trunc8 a) := by
  have ht8 := gamma'_trunc8 interp S gClean23209 a
  have hγ : gamma interp S gClean23209 (DY.Trunc.trunc8 a) = bsOut := by
    rw [gamma_trunc8, ha.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [ht8] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons] at hx
  rcases hx with rfl | hxa
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut = (gamma interp S gClean23209 a).take 8; rw [ha.1, hout],
       fun _ => rfl, fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact ha.2 x hxa

private theorem sab_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {ver : UInt8} {rk : DY.Bytes} {c pc : UInt32} {ct pq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {wireBs : HwBytes}
    (hγw : gamma interp S gClean23209 (DY.TrWire.trWireMsg ver rk c pc ct pq ev) = wireBs)
    (hrk : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 rk)
    (hct : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 ct)
    (hpq : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 pq)
    (hmem : mkNai wireBs ∈ masterN05) :
    SafeAndBytes interp S pts wireBs (DY.TrWire.trWireMsg ver rk c pc ct pq ev) := by
  have htw := gamma'_trWireMsg interp S gClean23209 ver rk c pc ct pq ev
  have hbw : (gamma' interp S gClean23209 (DY.TrWire.trWireMsg ver rk c pc ct pq ev)).bytes =
      wireBs := hγw
  rw [htw] at hbw
  refine ⟨hγw, fun x hx => ?_⟩
  rw [htw] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · refine Or.inr (Or.inr ⟨mkNai wireBs, hmem, ⟨hbw.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    rw [assumedInjective_trWireMsg]; intro h; cases h
  · exact hrk x hxrk
  · exact hct x hxct
  · exact hpq x hxpq

private theorem sab_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {bsSk pkBs : HwBytes} {sk : DY.Bytes}
    (hγpk : gamma interp S gClean23209 (DY.PQKem.kemPk sk) = pkBs)
    (hsk : SafeAndBytes interp S pts bsSk sk) :
    SafeAndBytes interp S pts pkBs (DY.PQKem.kemPk sk) := by
  refine ⟨hγpk, fun x hx => ?_⟩
  rw [gamma'_kemPk] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact hsk.2 x hx

private theorem sab_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {tagCt tagSs : Nat} {bsPk bsE ctBs ssBs : HwBytes} {pk e : DY.Bytes}
    (hpk : SafeAndBytes interp S pts bsPk pk) (he : SafeAndBytes interp S pts bsE e)
    (hpk1568 : bsPk.length = 1568) (he32 : bsE.length = 32)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps bsPk bsE = (ctBs, ssBs))
    (hshCt : tagCt ≠ 0 →
      (gamma' interp S gClean23209 (DY.PQKem.kemEncap pk e).1).shape = n05ShapeFn interp S tagCt)
    (hshSs : tagSs ≠ 0 →
      (gamma' interp S gClean23209 (DY.PQKem.kemEncap pk e).2).shape = n05ShapeFn interp S tagSs)
    (hmemCt : mkAi tagCt ctBs ∈ masterN05) (hmemSs : mkAi tagSs ssBs ∈ masterN05) :
    SafeAndBytes interp S pts ctBs (DY.PQKem.kemEncap pk e).1 ∧
    SafeAndBytes interp S pts ssBs (DY.PQKem.kemEncap pk e).2 := by
  have hpk_len : (gamma interp S gClean23209 pk).length = 1568 := by rw [hpk.1]; exact hpk1568
  have he_len : (gamma interp S gClean23209 e).length = 32 := by rw [he.1]; exact he32
  let pkV : List.Vector (BitVec 8) 1568 := ⟨gamma interp S gClean23209 pk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨gamma interp S gClean23209 e, he_len⟩
  have henc_i := hReal.2.2.2.2.2.1 pkV eV
  have hEnc' : CryptoGames.MLKEM.kyber1024Encaps (gamma interp S gClean23209 pk)
      (gamma interp S gClean23209 e) = (ctBs, ssBs) := by rwa [hpk.1, he.1]
  have hfst : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = ctBs :=
    congrArg Prod.fst hEnc'
  have hsnd : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = ssBs :=
    congrArg Prod.snd hEnc'
  have hct_len : ctBs.length = 1568 := hfst ▸ (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.2
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S gClean23209 pk, gamma interp S gClean23209 e] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc_i
  rw [hfst, hsnd] at henc_i
  have hk1 : gamma' interp S gClean23209 (DY.PQKem.kemEncap pk e).1 =
      node ctBs (DY.PQKem.kemEncap pk e).1
        (DY.PQKem.kemEncap (gamma' interp S gClean23209 pk).shape
          (gamma' interp S gClean23209 e).shape).1
        [gamma' interp S gClean23209 pk, gamma' interp S gClean23209 e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
      (concretizeAll interp S gClean23209)) = _
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp)
          (concretizeAll interp S gClean23209)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]
    change (if (gamma interp S gClean23209 e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S gClean23209 pk, gamma interp S gClean23209 e]).getD []).take 1568) _ _ _ = _
    rw [henc_i, Option.getD_some, List.take_left' hct_len]; rfl
  have hk2 : gamma' interp S gClean23209 (DY.PQKem.kemEncap pk e).2 =
      node ssBs (DY.PQKem.kemEncap pk e).2
        (DY.PQKem.kemEncap (gamma' interp S gClean23209 pk).shape
          (gamma' interp S gClean23209 e).shape).2
        [gamma' interp S gClean23209 pk, gamma' interp S gClean23209 e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
      (concretizeAll interp S gClean23209)) = _
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S)
          (concretizeAll interp S gClean23209)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]
    change (if (gamma interp S gClean23209 e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S gClean23209 pk, gamma interp S gClean23209 e]).getD []).drop 1568) _ _ _ = _
    rw [henc_i, Option.getD_some, List.drop_left' hct_len]; rfl
  refine ⟨⟨by unfold gamma; rw [hk1]; rfl, fun x hx => ?_⟩,
          ⟨by unfold gamma; rw [hk2]; rfl, fun x hx => ?_⟩⟩
  · rw [hk1] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxpk | hxe
    · exact Or.inr (Or.inr ⟨_, hmemCt,
        ⟨rfl, fun _ => rfl, fun hnz => by have := hshCt hnz; rw [hk1] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk.2 x hxpk
    · exact he.2 x hxe
  · rw [hk2] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxpk | hxe
    · exact Or.inr (Or.inr ⟨_, hmemSs,
        ⟨rfl, fun _ => rfl, fun hnz => by have := hshSs hnz; rw [hk2] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk.2 x hxpk
    · exact he.2 x hxe

private theorem sab_kemRejKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {sk ct : DY.Bytes} {rejBs : HwBytes}
    (hγ : gamma interp S gClean23209 (DY.PQKem.kemRejKey sk ct) = rejBs)
    (hsk : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 sk)
    (hct : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 ct)
    (hmem : mkNai rejBs ∈ masterN05) :
    SafeAndBytes interp S pts rejBs (DY.PQKem.kemRejKey sk ct) := by
  have hkr := gamma'_kemRejKey interp S gClean23209 sk ct
  have hbr : (gamma' interp S gClean23209 (DY.PQKem.kemRejKey sk ct)).bytes = rejBs := hγ
  rw [hkr] at hbr
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hkr] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxsk | hxct
  · refine Or.inr (Or.inr ⟨mkNai rejBs, hmem, ⟨hbr.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    rw [assumedInjective_kemRejKey]; intro h; cases h
  · exact hsk x hxsk
  · exact hct x hxct

private theorem sab_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsA bsP : HwBytes} {a p : DY.Bytes}
    (ha : SafeAndBytes interp S pts bsA a) (hp : SafeAndBytes interp S pts bsP p) :
    SafeAndBytes interp S pts (spqrInitFast bsA bsP) (DY.Spqr.spqrInit a p) := by
  have hsi := gamma'_spqrInit_real interp gClean23209 hSpqr a p
  refine ⟨by unfold gamma; rw [hsi]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, ha.1, hp.1],
          fun x hx => ?_⟩
  rw [hsi] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hxa | hxp
  · exact ha.2 x hxa
  · exact hp.2 x hxp

private theorem sab_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsA bsP bsI : HwBytes} {a p i : DY.Bytes}
    (ha : SafeAndBytes interp S pts bsA a) (hp : SafeAndBytes interp S pts bsP p)
    (hi : SafeAndBytes interp S pts bsI i) :
    SafeAndBytes interp S pts (spqrKeyBytes (spqrChainKeyFast bsA bsP bsI))
      (DY.Spqr.spqrChainKey a p i) := by
  have hsc := gamma'_spqrChainKey_real interp gClean23209 hSpqr a p i
  refine ⟨by unfold gamma; rw [hsc]; dsimp only [spqrKeyNode, opaqueNode]
             rw [← gamma, ← gamma, ← gamma, ha.1, hp.1, hi.1], fun x hx => ?_⟩
  rw [hsc] at hx
  simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxa | hxp | hxi
  · exact ha.2 x hxa
  · exact hp.2 x hxp
  · exact hi.2 x hxi

private theorem sab_spqrSendState_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S pts bsSt st) (hc : SafeAndBytes interp S pts bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState bsSt bsC = bsOut) :
    SafeAndBytes interp S pts bsOut (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hss : gamma' interp S gClean23209
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S gClean23209 st, gamma' interp S gClean23209 c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S gClean23209)]
    dsimp only [concretizeSpqrSendState]
    exact congrArg (fun x => opaqueNode x [gamma' interp S gClean23209 st, gamma' interp S gClean23209 c])
      ((congrFun (congrFun hSpqr.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState
          (gamma interp S gClean23209 st) (gamma interp S gClean23209 c) = bsOut
        rw [hst.1, hc.1, hout]))
  refine ⟨by unfold gamma; rw [hss]; rfl, fun x hx => ?_⟩
  rw [hss] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrSendMsg_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S pts bsSt st) (hc : SafeAndBytes interp S pts bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg bsSt bsC = bsOut) :
    SafeAndBytes interp S pts bsOut (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hsm : gamma' interp S gClean23209
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S gClean23209 st, gamma' interp S gClean23209 c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
      (concretizeAll interp S gClean23209)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg]
    exact congrArg (fun x => opaqueNode x [gamma' interp S gClean23209 st, gamma' interp S gClean23209 c])
      ((congrFun (congrFun hSpqr.2.2.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg
          (gamma interp S gClean23209 st) (gamma interp S gClean23209 c) = bsOut
        rw [hst.1, hc.1, hout]))
  refine ⟨by unfold gamma; rw [hsm]; rfl, fun x hx => ?_⟩
  rw [hsm] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_trMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S pts bsSalt salt)
    (hseed : SafeAndBytes interp S pts bsSeed seed)
    (ht0 : n05TagTerm base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : n05TagTerm (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : n05TagTerm (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : n05TagTerm (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ masterN05) :
    SafeAndBytes interp S pts (trMsgKeysCkBs bsSalt bsSeed) (trMsgKeys salt seed).cipherKey ∧
    SafeAndBytes interp S pts (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey ∧
    SafeAndBytes interp S pts (trMsgKeysIvBs bsSalt bsSeed) (trMsgKeys salt seed).iv := by
  have hwmk : SafeAndBytes interp S pts localWhisperMessageKeysBytes (lit "WhisperMessageKeys") :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperMessageKeys")
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hb1 : SafeAndBytes interp S pts bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S pts bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S pts bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hc1 := sab_concat bs_wmk1 hwmk hb1
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hc2 := sab_concat bs_wmk2 hwmk hb2
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hc3 := sab_concat bs_wmk3 hwmk hb3
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  dsimp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock1,
    DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock3, hmac]
  have hprk := sab_kdf (trMsgKeysPrkBs bsSalt bsSeed) hReal (tag := base) hsalt hseed
    (fun _ => by unfold n05ShapeFn; rw [ht0]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hck := sab_kdf (trMsgKeysCkBs bsSalt bsSeed) hReal (tag := base + 1) hprk hc1
    (fun _ => by unfold n05ShapeFn; rw [ht1]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hck_c2 := sab_concat (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2) hck hc2
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hmk := sab_kdf (trMsgKeysMkBs bsSalt bsSeed) hReal (tag := base + 2) hprk hck_c2
    (fun _ => by unfold n05ShapeFn; rw [ht2]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hmk_c3 := sab_concat (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3) hmk hc3
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hiv := sab_kdf (trMsgKeysIvBs bsSalt bsSeed) hReal (tag := base + 3) hprk hmk_c3
    (fun _ => by unfold n05ShapeFn; rw [ht3]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  exact ⟨hck, hmk, hiv⟩

private theorem sab_trialMac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hmk : SafeAndBytes interp S pts (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey)
    (ha : SafeAndBytes interp S pts bsA a) (hb : SafeAndBytes interp S pts bsB b)
    (hw : SafeAndBytes interp S pts bsW w)
    (ht4 : n05TagTerm macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : n05TagTerm (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ masterN05) :
    SafeAndBytes interp S pts (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
      (computeMac (trMsgKeys salt seed).macKey a b w) := by
  unfold computeMac hmac
  have hbw := sab_concat (bsB ++ bsW) hb hw
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have habw := sab_concat (bsA ++ (bsB ++ bsW)) ha hbw
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hfmac := sab_kdf (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW)))
    hReal (tag := macBase) hmk habw
    (fun _ => by unfold n05ShapeFn; rw [ht4]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  exact sab_trunc8 (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
    (tag := macBase + 1) hfmac
    (fun _ => by unfold n05ShapeFn; rw [ht5]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [computeMacBs, List.mem_cons, true_or, or_true]))

/-! ## 5. Full `#05` Bundle & `not_nextEventCollides_ev2_n05_real` -/

private theorem not_bobStartCollides_n05_23209_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs : GhostAndSemMatchSetup interp r S gClean23209)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S gClean23209
        (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64))
        pN05 xN05 := by
  have hc := hf_hb.1.2.1
  have hReal := hf_hb.1.2.2
  have ha : r.alice = "alice" := hf_hb.2.2.1
  have hb : r.bob = "bob" := hf_hb.2.2.2
  have hopk : r.withOpk = false := hf_hb.1.1.2.1
  have hl := cert_lengths_n05
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, hl23⟩, hl24⟩, hlPk⟩
  have hlCk1 : (trMsgKeysCkBs bs_salt1 bs_seed1).length = 32 := hmacSha256Fast_len32 _ _
  have hlIv1 : 16 ≤ (trMsgKeysIvBs bs_salt1 bs_seed1).length := by
    have h32 : (trMsgKeysIvBs bs_salt1 bs_seed1).length = 32 := hmacSha256Fast_len32 _ _; omega
  let pts : List DY.Bytes := [tRnd 31 32]
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, hpqr_gam⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, _, _, _, _, _, _, hwire1_gam, hmac1_gam, _⟩ :=
    gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  have hrej_gam := gamma_rejN05_eq hf hf_hb hgs hkpk
  have hzero : SafeAndBytes interp S pts zeroSaltBytes DY.Spqr.zeroKey :=
    sab_lit rfl (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hdisc : SafeAndBytes interp S pts discontinuityBytes DY.Libsignal.PQXDH.discontinuity :=
    sab_lit rfl (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hpqlbl : SafeAndBytes interp S pts pqxdhLabelBytes DY.Libsignal.PQXDH.pqxdhLabel :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024")
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hwrlbl : SafeAndBytes interp S pts whisperRatchetBytes (lit "WhisperRatchet") :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperRatchet")
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have ha2b : SafeAndBytes interp S pts spqrA2BBytes spqrA2B :=
    sab_lit rfl (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hidx1 : SafeAndBytes interp S pts spqrIdx1Bytes (DY.Spqr.encodeSpqrIndexTerm 1) :=
    sab_lit rfl (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hb0 : SafeAndBytes interp S pts bs_b0 (DY.Literal.literalToBytes ⟨#[0]⟩) :=
    sab_lit_short (by decide) rfl
  have hb1 : SafeAndBytes interp S pts bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S pts bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S pts bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hb5 : SafeAndBytes interp S pts bs_b5 (litByte 5) := sab_lit_short (by decide) rfl
  have halice : SafeAndBytes interp S pts aliceUtf8Fast
      (DY.Literal.literalToBytes ("alice".toUTF8)) :=
    sab_lit_short (by rw [alice_utf8_sizes.2]; decide) (ofByteArray_toUTF8_eq "alice")
  have hbob : SafeAndBytes interp S pts bobUtf8Fast
      (DY.Literal.literalToBytes ("bob".toUTF8)) :=
    sab_lit_short (by rw [bob_utf8_sizes.2]; decide) (ofByteArray_toUTF8_eq "bob")
  have hikASk := sab_rand (pts := pts) (tag := 1) (isPt := false) (by decide) hr0
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_ikASk, List.mem_cons, true_or, or_true]))
  have hikBSk := sab_rand (pts := pts) (tag := 2) (isPt := false) (by decide) hr5
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_ikBSk, List.mem_cons, true_or, or_true]))
  have hspkBSk := sab_rand (pts := pts) (tag := 3) (isPt := false) (by decide) hr10
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_spkBSk, List.mem_cons, true_or, or_true]))
  have hpqskB := sab_rand (pts := pts) (tag := 4) (isPt := false) (by decide) hr16
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_pqskB, List.mem_cons, true_or, or_true]))
  have hekSk := sab_rand (pts := pts) (tag := 5) (isPt := false) (by decide) hr22
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_ekSk, List.mem_cons, true_or, or_true]))
  have hkybEnt := sab_rand (pts := pts) (tag := 6) (isPt := false) (by decide) hr23
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_kyberEnt, List.mem_cons, true_or, or_true]))
  have hdhsASk := sab_rand (pts := pts) (tag := 7) (isPt := false) (by decide) hr24
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_dhsASk, List.mem_cons, true_or, or_true]))
  have hcoins1 := sab_rand (pts := pts) (tag := 8) (isPt := false) (by decide) hr32
    (fun _ => rfl) (fun h => Bool.noConfusion h)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_coins1, List.mem_cons, true_or, or_true]))
  have hpt1 := sab_rand (pts := pts) (tag := 10) (isPt := true) (by decide) hr31
    (fun _ => rfl) (fun _ => List.mem_cons_self)
    (mem_csRandsN05 (by simp only [csRandsN05, bs_pt1, List.mem_cons, true_or, or_true]))
  have hikAPk := sab_dhPk bs_ikAPk hReal (tag := 11) hikASk hl0 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hikBPk := sab_dhPk bs_ikBPk hReal (tag := 12) hikBSk hl5 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hspkBPk := sab_dhPk bs_spkBPk hReal (tag := 13) hspkBSk hl10 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hekPk := sab_dhPk bs_ekPk hReal (tag := 14) hekSk hl22 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hdhsAPk := sab_dhPk bs_dhsAPk hReal (tag := 15) hdhsASk hl24 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hserIkA : SafeAndBytes interp S pts bs_serIkA stA0Pure.myIk :=
    sab_concat bs_serIkA hb5 hikAPk
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hserIkB : SafeAndBytes interp S pts bs_serIkB stA0Pure.peerIk :=
    sab_concat bs_serIkB hb5 hikBPk
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hpqpkB : SafeAndBytes interp S pts compKyberPk (DY.PQKem.kemPk (tRnd 16 64)) :=
    sab_kemPk
      (by unfold gamma; rw [gamma'_kemPk]; dsimp only [opaqueNode]; rw [← gamma, hr16]; exact hkpk)
      hpqskB
  obtain ⟨ho1Ct, ho1Ss⟩ := sab_kemEncap hReal (tagCt := 17) (tagSs := 18)
    hpqpkB hkybEnt hlPk hl23 compKyberRow0_encaps_decaps.1
    (fun _ => rfl) (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hdh1 := sab_agree bs_dh1 hc hReal (tag := 19) hikASk hspkBSk hikAPk hspkBPk hl0 hl10
    (fun _ => rfl) (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hdh2 := sab_agree bs_dh2 hc hReal (tag := 20) hekSk hikBSk hekPk hikBPk hl22 hl5
    (fun _ => rfl) (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hdh3 := sab_agree bs_dh3 hc hReal (tag := 21) hekSk hspkBSk hekPk hspkBPk hl22 hl10
    (fun _ => rfl) (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hdhInit := sab_agree bs_dhInit hc hReal (tag := 22) hdhsASk hspkBSk hdhsAPk hspkBPk hl24 hl10
    (fun _ => rfl) (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hpq1 := sab_concat bs_pq1 hpqlbl hb1
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hpq2 := sab_concat bs_pq2 hpqlbl hb2
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hpq3 := sab_concat bs_pq3 hpqlbl hb3
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hwr1 := sab_concat bs_wr1 hwrlbl hb1
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hwr2 := sab_concat bs_wr2 hwrlbl hb2
    (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  -- Clean Alice PQXDH & Triple Ratchet schedule
  have hikm3 := sab_concat bs_pqIkm3 hdh3 ho1Ss
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hikm2 := sab_concat bs_pqIkm2 hdh2 hikm3
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hikm1 := sab_concat bs_pqIkm1 hdh1 hikm2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hikm := sab_concat bs_pqIkm hdisc hikm1
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hpqPrk := sab_kdf bs_pqPrk hReal (tag := 24) hzero hikm (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hkeysRk : SafeAndBytes interp S pts bs_keysRk o1Pure.keys.rk :=
    sab_kdf bs_keysRk hReal (tag := 25) hpqPrk hpq1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hkeysC2 := sab_concat bs_keysC2 hkeysRk hpq2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hkeysCk : SafeAndBytes interp S pts bs_keysCk o1Pure.keys.ck :=
    sab_kdf bs_keysCk hReal (tag := 26) hpqPrk hkeysC2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hkeysC3 := sab_concat bs_keysC3 hkeysCk hpq3
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hkeysPqr : SafeAndBytes interp S pts bs_keysPqr o1Pure.keys.pqr :=
    sab_kdf bs_keysPqr hReal (tag := 27) hpqPrk hkeysC3 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA0Prk := sab_kdf bs_stA0Prk hReal (tag := 28) hkeysRk hdhInit (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA0Rk : SafeAndBytes interp S pts bs_stA0Rk stA0Pure.rk :=
    sab_kdf bs_stA0Rk hReal (tag := 29) hstA0Prk hwr1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA0C2 := sab_concat bs_stA0C2 hstA0Rk hwr2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA0Cks : SafeAndBytes interp S pts bs_stA0Cks stA0Pure.cks :=
    sab_kdf bs_stA0Cks hReal (tag := 30) hstA0Prk hstA0C2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA0Sid : SafeAndBytes interp S pts bs_stA0Sid stA0Pure.sid :=
    sab_concat bs_stA0Sid hdhsAPk hkeysRk
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hpqr_eq : bs_keysPqr = pqr_23209 := hkeysPqr.1.symm.trans hpqr_gam
  have hkeysPqr_pqr : SafeAndBytes interp S pts pqr_23209 o1Pure.keys.pqr := hpqr_eq ▸ hkeysPqr
  have hspqrA0 : SafeAndBytes interp S pts spqrA0_23209 stA0Pure.spqr :=
    sab_spqrInit hSpqr hkeysPqr_pqr ha2b
  have hspqrA1 : SafeAndBytes interp S pts spqrA1_23209 (stA1Pure 64).spqr :=
    sab_spqrSendState_direct hSpqr hspqrA0 hcoins1 realSpqrSendState_23209
  have hpqMsg1 := sab_spqrSendMsg_direct hSpqr hspqrA0 hcoins1
    Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.realSpqrSendMsg_23209
  have hsalt1 : SafeAndBytes interp S pts bs_salt1 key0Pure :=
    sab_spqrChainKey hSpqr hkeysPqr ha2b hidx1
  have hseed1 : SafeAndBytes interp S pts bs_seed1 (kdfCk stA0Pure.cks).2 :=
    sab_kdf bs_seed1 hReal (tag := 31) hstA0Cks hb1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hstA1Cks : SafeAndBytes interp S pts bs_stA1Cks (stA1Pure 64).cks :=
    sab_kdf bs_stA1Cks hReal (tag := 32) hstA0Cks hb2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  obtain ⟨htg40_ck, htg40_mk, htg40_iv⟩ :=
    sab_trMsgKeys (base := 40) (macBase := 44) (bsA := bs_serIkA) (bsB := bs_serIkB)
      (bsW := bs_wire1) (a := stA0Pure.myIk) (b := stA0Pure.peerIk)
      (w := (encSig1Pure 64).2.wire) hReal hsalt1 hseed1 rfl rfl rfl rfl mem_tg40
  have hct1 : SafeAndBytes interp S pts bs_ct1 (encSig1Pure 64).2.ciphertext :=
    sab_symEnc bs_ct1 hReal (tag := 33) htg40_ck htg40_iv hpt1 hlCk1 hlIv1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hwire1 : SafeAndBytes interp S pts bs_wire1 (encSig1Pure 64).2.wire :=
    sab_trWire hwire1_gam hdhsAPk.2 hct1.2 hpqMsg1.2
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have htg40_mac := sab_trialMac (base := 40) (macBase := 44) hReal htg40_mk
    hserIkA hserIkB hwire1 rfl rfl mem_tg40
  have hmac_eq_bs :
      computeMacBs (trMsgKeysMkBs bs_salt1 bs_seed1) bs_serIkA bs_serIkB bs_wire1 = mac1_23209 :=
    htg40_mac.1.symm.trans hmac1_gam
  have hm1 : SafeAndBytes interp S pts bs_m1 (encMsg1Pure 64) :=
    sab_concat bs_m1 hwire1 htg40_mac
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
      (congrArg (bs_wire1 ++ ·) hmac_eq_bs)
  -- `#05` `ctN05`, `rejN05`, `keysN05`, `chN05`, `seedN05`, `cks1N05`, `saltN05`, and trial groups
  have h42 : SafeAndBytes interp S pts bs_42 (litOf [0x42#8]) :=
    ⟨gamma_litOf_eq interp S gClean23209 [0x42#8], safeMemoReal_litOf_short (by decide)⟩
  have hctN05 : SafeAndBytes interp S pts bs_ctN05 ctN05 :=
    sab_concat bs_ctN05 ho1Ct h42
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hrejN05 : SafeAndBytes interp S pts n05DefaultRejKey rejN05 :=
    sab_kemRejKey hrej_gam hpqskB.2 hctN05.2
      (mem_csLitsN05 (by simp only [csLitsN05, List.mem_cons, true_or, or_true]))
  have hn05Ikm3 := sab_concat bs_n05Ikm3 hdh3 hrejN05
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Ikm2 := sab_concat bs_n05Ikm2 hdh2 hn05Ikm3
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Ikm1 := sab_concat bs_n05Ikm1 hdh1 hn05Ikm2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Ikm := sab_concat bs_n05Ikm hdisc hn05Ikm1
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Prk := sab_kdf bs_n05Prk hReal (tag := 60) hzero hn05Ikm (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Rk : SafeAndBytes interp S pts bs_n05Rk keysN05.rk :=
    sab_kdf bs_n05Rk hReal (tag := 61) hn05Prk hpq1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05KeysC2 := sab_concat bs_n05KeysC2 hn05Rk hpq2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Ck : SafeAndBytes interp S pts bs_n05Ck keysN05.ck :=
    sab_kdf bs_n05Ck hReal (tag := 62) hn05Prk hn05KeysC2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05KeysC3 := sab_concat bs_n05KeysC3 hn05Ck hpq3
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Pqr : SafeAndBytes interp S pts bs_n05Pqr keysN05.pqr :=
    sab_kdf bs_n05Pqr hReal (tag := 63) hn05Prk hn05KeysC3 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05ChPrk := sab_kdf bs_n05ChPrk hReal (tag := 64) hn05Rk hdhInit (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05ChRk := sab_kdf bs_n05ChRk hReal (tag := 65) hn05ChPrk hwr1 (fun _ => rfl)
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05ChC2 := sab_concat bs_n05ChC2 hn05ChRk hwr2
    (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Ch : SafeAndBytes interp S pts bs_n05Ch chN05 :=
    sab_kdf bs_n05Ch hReal (tag := 66) hn05ChPrk hn05ChC2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Seed : SafeAndBytes interp S pts bs_n05Seed seedN05 :=
    sab_kdf bs_n05Seed hReal (tag := 67) hn05Ch hb1 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Cks1 : SafeAndBytes interp S pts bs_n05Cks1 cks1N05 :=
    sab_kdf bs_n05Cks1 hReal (tag := 68) hn05Ch hb2 (fun _ => rfl)
      (mem_csBodyN05 (by simp only [List.mem_cons, true_or, or_true]))
  have hn05Salt : SafeAndBytes interp S pts bs_n05Salt saltN05 :=
    sab_spqrChainKey hSpqr hn05Pqr ha2b hidx1
  obtain ⟨htg70_ck, htg70_mk, htg70_iv⟩ :=
    sab_trMsgKeys (base := 70) (macBase := 74) (bsA := bs_serIkA) (bsB := bs_serIkB)
      (bsW := bs_wire1) (a := stA0Pure.myIk) (b := stA0Pure.peerIk)
      (w := (encSig1Pure 64).2.wire) hReal hsalt1 hn05Seed rfl rfl rfl rfl mem_tg70
  have htg70_mac := sab_trialMac (base := 70) (macBase := 74) hReal htg70_mk
    hserIkA hserIkB hwire1 rfl rfl mem_tg70
  obtain ⟨htg80_ck, htg80_mk, htg80_iv⟩ :=
    sab_trMsgKeys (base := 80) (macBase := 84) (bsA := bs_serIkA) (bsB := bs_serIkB)
      (bsW := bs_wire1) (a := stA0Pure.myIk) (b := stA0Pure.peerIk)
      (w := (encSig1Pure 64).2.wire) hReal hzero hn05Seed rfl rfl rfl rfl mem_tg80
  have htg80_mac := sab_trialMac (base := 80) (macBase := 84) hReal htg80_mk
    hserIkA hserIkB hwire1 rfl rfl mem_tg80
  -- Prefix `TRState` & `storedSecrets` coverage on `t6Clean 64`
  have hstA0_sm : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05
      (DY.Comparse.serialize (⟨"alice", stA0Pure⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA0Pure⟩)
      (cLast := { ratchetKey := o1Pure.spk, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqrA0.2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hserIkA.2
      · exact hserIkB.2
      · exact hstA0Rk.2
      · exact hdhsASk.2
      · exact hstA0Cks.2
      · exact hstA0Sid.2
    · intro c hcm; simp only [stA0Pure, aliceSt, List.mem_singleton] at hcm
      subst hcm; exact ⟨hspkBPk.2, hkeysCk.2⟩
  have hstA1_sm : SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05
      (DY.Comparse.serialize (⟨"alice", stA1Pure 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA1Pure 64⟩)
      (cLast := { ratchetKey := o1Pure.spk, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqrA1.2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hserIkA.2
      · exact hserIkB.2
      · exact hstA0Rk.2
      · exact hdhsASk.2
      · exact hstA1Cks.2
      · exact hstA0Sid.2
    · intro c hcm; simp only [stA1Pure, encSt, stA0Pure, aliceSt, List.mem_singleton] at hcm
      subst hcm; exact ⟨hspkBPk.2, hkeysCk.2⟩
  have hsec_sm : ∀ t ∈ pqSecrets7003,
      SafeMemoReal interp S gClean23209 pts (n05ShapeFn interp S) masterN05 t := by
    have hb1_lit : SafeAndBytes interp S pts bs_b1 (DY.Literal.literalToBytes ⟨#[1]⟩) :=
      sab_lit_short (by decide) rfl
    have hserF : (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false =
        [DY.Literal.literalToBytes ⟨#[0]⟩] := bool_serialize_eq false
    have hserT : (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true =
        [DY.Literal.literalToBytes ⟨#[1]⟩] := bool_serialize_eq true
    have h1 : DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
        _root_.Comparse.concatPrefixes
          [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
           DY.Literal.literalToBytes "alice".toUTF8,
           DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
          (tRnd 0 32) := by
      rw [serialize_local_pqxdh_eq_bridge]
      dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
        List.cons_append, List.nil_append]
    have h2 : DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
        _root_.Comparse.concatPrefixes
          [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
           DY.Literal.literalToBytes "bob".toUTF8,
           DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
          (tRnd 5 32) := by
      rw [serialize_local_pqxdh_eq_bridge]
      dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
        List.cons_append, List.nil_append]
    have h3 : DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
        _root_.Comparse.concatPrefixes
          [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
           DY.Literal.literalToBytes "bob".toUTF8,
           DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[1]⟩]
          (tRnd 10 32) := by
      rw [serialize_local_pqxdh_eq_bridge]
      dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
        List.cons_append, List.nil_append]
    have h4 : DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
        _root_.Comparse.concatPrefixes
          [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
           DY.Literal.literalToBytes "bob".toUTF8,
           DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
          (tRnd 16 64) := by
      rw [serialize_local_pqxdh_eq_bridge]
      dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
        List.cons_append, List.nil_append]
    intro t ht
    simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [h1]
      exact (sab_concatPrefixes (psBs := secIkAPrefixesBs)
        (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit
          (.cons hb0 (.cons halice (.cons hb0 (.cons hb0 .nil))))))))) hikASk
        (fun _ h => mem_csSecretsN05
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))).2
    · rw [h2]
      exact (sab_concatPrefixes (psBs := secIkBPrefixesBs)
        (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit
          (.cons hb0 (.cons hbob (.cons hb0 (.cons hb0 .nil))))))) hikBSk
        (fun _ h => mem_csSecretsN05
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))).2
    · rw [h3]
      exact (sab_concatPrefixes (psBs := secSpkBPrefixesBs)
        (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit
          (.cons hb0 (.cons hbob (.cons hb0 (.cons hb1_lit .nil))))))) hspkBSk
        (fun _ h => mem_csSecretsN05
          (List.mem_append_left _ (List.mem_append_right _ h)))).2
    · rw [h4]
      exact (sab_concatPrefixes (psBs := secPqskBPrefixesBs)
        (.cons hb1_lit (.cons hb1_lit (.cons hb1_lit
          (.cons hb0 (.cons hbob (.cons hb1_lit (.cons hb0 .nil))))))) hpqskB
        (fun _ h => mem_csSecretsN05 (List.mem_append_right _ h))).2
  have hPref : ∀ t ∈ prefixTerms r (t6Clean 64) (visClean2 64),
      SafeMemoReal interp S gClean23209 (plaintextTerms (visClean2 64) ++ [])
        (n05ShapeFn interp S) masterN05 t := by
    rw [plaintextTerms_visClean2, List.append_nil]
    intro t ht
    dsimp only [prefixTerms, principalTerms] at ht
    rw [sendTerms_visClean2, storedStates_t6Clean ha hb hopk, storedSecrets_t6Clean,
        plaintextTerms_visClean2] at ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsec) | hpt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsnd
      rcases hsnd with rfl | rfl | rfl
      · exact hekPk.2
      · exact ho1Ct.2
      · exact hm1.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact hstA0_sm
      · exact hstA1_sm
    · exact hsec_sm t hsec
    · simp only [List.mem_singleton] at hpt; subst hpt; exact hpt1.2
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  have hparse : parseTrSignalMsg xN05.msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  rw [hparse]; dsimp only
  rw [runTrace_ssClean2 ha hb hopk, honestSaltsOf_ssClean2 ha hb hopk]
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_of_view_none ctN05_view_encap_none hkm
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, _, hsingleton⟩
    · rw [hnil, List.flatMap_nil, List.append_nil] at hmemo
      refine not_memoCollisionOn_of_safeMemoReal masterCandOk_masterN05 hPref ?_ hmemo
      rw [plaintextTerms_visClean2, List.append_nil]
      intro t ht
      simp only [xN05, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hekPk.2
      · exact hctN05.2
      · exact hm1.2
    · rw [hsingleton] at hmemo
      refine not_memoCollisionOn_of_safeMemoReal masterCandOk_masterN05 hPref ?_ hmemo
      rw [plaintextTerms_visClean2, List.append_nil]
      intro t ht
      simp only [xN05, trialTerms, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | hdec0 |
        rfl | rfl | rfl | rfl | hdec1
      · exact hekPk.2
      · exact hctN05.2
      · exact hm1.2
      · exact hn05Rk.2
      · exact hn05Ck.2
      · exact hn05Pqr.2
      · exact hn05Ch.2
      · exact hn05Cks1.2
      · exact htg80_ck.2
      · exact htg80_mk.2
      · exact htg80_iv.2
      · exact htg80_mac.2
      · rw [symDec_symEnc_mem_eq hdec0]; exact hpt1.2
      · exact htg70_ck.2
      · exact htg70_mk.2
      · exact htg70_iv.2
      · exact htg70_mac.2
      · rw [symDec_symEnc_mem_eq hdec1]; exact hpt1.2
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, hown_sub, hsingleton⟩
    · rw [hnil] at hmac
      exact not_macTagForgeryOrCollision_nil hmac
    · rw [hsingleton] at hmac
      have hmd := cert_macDisjointN05
      unfold macDisjointN05Bool at hmd
      simp only [forceListBV8_eq, Bool.and_eq_true, bne_iff_ne] at hmd
      refine not_macTagForgeryOrCollision_of_ne (fun ctx hctx seed hseed k hk => ?_) hmac
      rcases List.mem_singleton.mp hctx with rfl
      injection hseed with hseed'; subst hseed'
      dsimp only
      rw [gamma_computeMac_trMsgKeys_real S gClean23209 hReal,
          hn05Seed.1, hserIkA.1, hserIkB.1, hwire1_gam, hmac1_gam]
      have hk_cases := hown_sub k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_cases
      rcases hk_cases with rfl | rfl
      · rw [hzero.1]; exact hmd.1
      · rw [hn05Salt.1]; exact hmd.2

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
