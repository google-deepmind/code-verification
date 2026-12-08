/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import Init.Data.String.Defs
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Shared Adversarial Combinators, Knowledge Lemmas, and Witness Traces

Defines symbolic `Runs` combinators, trace builders, and reachability wrappers for PQXDH and
Triple Ratchet adversary and compromise transitions in `DY.Libsignal.Composed.reachability`,
establishes `AttackerKnows` derivation lemmas for `HandshakeKeys` and forged bundles or prekey
messages, and constructs concrete reachable compromise witness traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.Composed.Adversary

open Symbolic.Proofs.DyWP.ComposedWP (append1_ev_at append2_ev_at append2_snd_at append_len at?_append_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev evIdxOf_append_ev_false evIdxOf_append_non evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk isCurrentSnapshot_append_self le_append2 le_append_of_le mem_evIdxOf messageSentAt_of_at? normalizeX25519Key_dhPk not_logged_of_evIdxOf someEventB_of_at? someEventB_of_evIdxOf_nil x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (bh1 cA0 cBOpk cB'Opk coins0Opk dhsAOpk
  dhsB1 evIdx evIdx_t4_false ikA ikB isCompromise key0Opk keys1 keysOpk kh1 khOpk length_wTrOpk
  m0Opk mem_evIdx mhOpk noCompromise_idx noCompromise_of_evIdx noCompromise_opk_idx not_logged
  o1 oOpk opkB pqm0Opk pqNonce pqskB recv7Opk seedB0Opk seedB0Opk_eq spkB spkNonce stA0 stA0Opk
  stB00 stB00Opk stB0'Opk t1 t1_eq t1_length t2 t2_eq t2_length t3 t3_eq t3_length t4 t4_eq
  t4_facts t4_ikA_at t4_ikB_at t4Opk t4Opk_length t4_length t4_reach t5 t5Opk t5Opk_length
  t5Opk_le_wTrOpk t5_aliceDone_at t5_length t5_reach t5_stA0_at t6 t6Opk t6Opk_length t6Opk_reach
  t7 t7Opk t8 t8_bobDone_at t8_length t8_reach wTrOpk wTrOpk_bobDone_at wTrOpk_reach wTr_le_facts)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.aliceStart
  Runs.aliceStartOpk Runs.bobStart Runs.bobStartOpk Runs.exposeCkr Runs.exposeCks Runs.exposeDhs
  Runs.exposeRk Runs.exposeSkipped Runs.exposeSpqr Runs.genPQPrekey Runs.genSignedPrekey
  Runs.getKey Runs.logEvent Runs.messageEncrypt Runs.receiveMessage Runs.registerIdentity
  Runs.guardTrace Runs.requireTracePredicate Runs.sendMessage StP StT agree_comm aliceOut
  aliceOutOpk aliceOutOpt aliceSt aliceStart_reachable aliceTr aliceTrOpk aliceTrOpt aliceTrOpt_le
  bobAgreement_honest bobAgreement_honest_opk bobOut bobSt0 bobStart_reachable breakDH_reachable
  breakKEM_reachable compromiseIK_reachable compromiseOPK_reachable compromisePQSPK_reachable
  compromiseSPK_reachable createChain_comm dec_ok encMsg encSig encTr encTr_le encTr_msg_at
  encTr_pq_at encTr_pq_pre evIdxOf_aliceTrOpt_false evIdxOf_encTr_pq exposeCkrTr exposeCksTr
  exposeDhsTr exposeKey_reachable exposeRkTr exposeSkippedTr exposeSkipped_reachable exposeSpqrTr
  exposeSpqr_reachable genOneTimePrekeyTr genPQPrekeyTr genSignedPrekeyTr invertDH_reachable
  invertKEM_reachable kemDecap_kemEncap mac_ok messageEncrypt_reachable parse_encMsg ratchetState
  reach_of_runs recvSt registerCorruptIdentity_reachable registerIdentityTr rnd runs_cast
  sendMessage_reachable skipTr skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (RecvChain SessionInfo KeyDir KeyComponent SignalMsg hmac kdfCk chainKeyAt
  createChain x25519LowOrder computeMac messageVersion maxReceiverChains maxForwardJumps u32Max
  lit litByte hkdfBlock1 hkdfBlock2 hkdfBlock3 zeroSalt consumeMessageKey
  findRecvChain setRecvChain recvChainFor TRState TREvent TRSignalMsg spqrA2B spqrB2A trMsgKeys
  trHonestWireMsg parseTrSignalMsg)
open PQXDH (PQXDHState PQXDHEvent KeyKind HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles serializedIk AliceHandshakeOut BobHandshakeOut aliceAgreement bobAgreement
  pqxdhKdf pqxdhIkm pqxdhLabel discontinuity agree isCanonicalKey encodeEC encodeKEM NoCompromise
  HonestRun KeyKnown IsHandshakeBlock LoggedBefore SessionStateExposed errToOption)

open Bytes.AttackerKnows (prove)

/-! ## Adversary and Compromise Transition Wrappers -/

theorem sendAttacker_reach {tr : ExecTrace} (h : tr.Reachable reachability) {b : Bytes}
    (hb : b.AttackerKnows tr) : (tr.append (NetE b)).Reachable reachability :=
  sendMessage_reachable h hb

@[expose] def regCorruptTr (tr : ExecTrace) (p : Participant) (ik : Bytes) : ExecTrace :=
  (tr.append (EvP (.IdentityRegistered p (dhPk ik) (Signature.vk ik) false))).append
    (EvP (.CompromisedIK p (dhPk ik)))

theorem Runs.registerCorruptIdentity {tr : ExecTrace} {p : Participant} {skIdx : Nat} {ik : Bytes}
    (hunreg : (!PQXDH.isRegisteredB tr p) = true) (hnet : tr.at? skIdx = some (NetE ik)) :
    Runs (PQXDH.registerCorruptIdentity p skIdx) tr () (regCorruptTr tr p ik) := by
  unfold PQXDH.registerCorruptIdentity
  exact Runs.bind (Runs.requireTracePredicate hunreg) (Runs.bind (Runs.receiveMessage hnet)
    (Runs.bind (Runs.logEvent _ _) (Runs.logEvent _ _)))

theorem regCorruptTr_reach {tr : ExecTrace} {p : Participant} {skIdx : Nat} {ik : Bytes}
    (hr : tr.Reachable reachability) (hunreg : (!PQXDH.isRegisteredB tr p) = true)
    (hnet : tr.at? skIdx = some (NetE ik)) : (regCorruptTr tr p ik).Reachable reachability :=
  reach_of_runs (Runs.registerCorruptIdentity hunreg hnet) (registerCorruptIdentity_reachable hr)

@[expose] def compIkTr (tr : ExecTrace) (p : Participant) (ik : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedIK p (dhPk ik)))).append (NetE ik)
theorem Runs.compromiseIK {tr : ExecTrace} {p : Participant} {idx : Nat} {ik : Bytes}
    (hst : tr.at? idx = some (StP p { kind := .identity, sk := ik })) :
    Runs (PQXDH.compromiseIK p idx) tr (tr.length + 1) (compIkTr tr p ik) := by
  unfold PQXDH.compromiseIK
  exact runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))) (append_len _ _) rfl
theorem compIkTr_reach {tr : ExecTrace} {p : Participant} {idx : Nat} {ik : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP p { kind := .identity, sk := ik })) :
    (compIkTr tr p ik).Reachable reachability :=
  reach_of_runs (Runs.compromiseIK hst) (compromiseIK_reachable hr)

@[expose] def compSpkTr (tr : ExecTrace) (b : Participant) (spk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedSPK b (dhPk spk)))).append (NetE spk)
theorem Runs.compromiseSPK {tr : ExecTrace} {b : Participant} {idx : Nat} {spk : Bytes}
    (hst : tr.at? idx = some (StP b { kind := .signedPrekey, sk := spk })) :
    Runs (PQXDH.compromiseSPK b idx) tr (tr.length + 1) (compSpkTr tr b spk) := by
  unfold PQXDH.compromiseSPK
  exact runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))) (append_len _ _) rfl
theorem compSpkTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {spk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .signedPrekey, sk := spk })) :
    (compSpkTr tr b spk).Reachable reachability :=
  reach_of_runs (Runs.compromiseSPK hst) (compromiseSPK_reachable hr)

@[expose] def compPqTr (tr : ExecTrace) (b : Participant) (pqsk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedPQSPK b (kemPk pqsk)))).append (NetE pqsk)
theorem Runs.compromisePQSPK {tr : ExecTrace} {b : Participant} {idx : Nat} {pqsk : Bytes}
    (hst : tr.at? idx = some (StP b { kind := .pqPrekey, sk := pqsk })) :
    Runs (PQXDH.compromisePQSPK b idx) tr (tr.length + 1) (compPqTr tr b pqsk) := by
  unfold PQXDH.compromisePQSPK
  exact runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))) (append_len _ _) rfl
theorem compPqTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {pqsk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .pqPrekey, sk := pqsk })) :
    (compPqTr tr b pqsk).Reachable reachability :=
  reach_of_runs (Runs.compromisePQSPK hst) (compromisePQSPK_reachable hr)

def compOpkTr (tr : ExecTrace) (b : Participant) (opk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedOPK b (dhPk opk)))).append (NetE opk)
theorem Runs.compromiseOPK {tr : ExecTrace} {b : Participant} {idx : Nat} {opk : Bytes}
    (hst : tr.at? idx = some (StP b { kind := .oneTimePrekey, sk := opk }))
    (hguard : (!PQXDH.opkUsedB tr b (dhPk opk)) = true) :
    Runs (PQXDH.compromiseOPK b idx) tr (tr.length + 1) (compOpkTr tr b opk) := by
  unfold PQXDH.compromiseOPK
  exact runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.requireTracePredicate hguard)
    (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))) (append_len _ _) rfl
theorem compOpkTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {opk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .oneTimePrekey, sk := opk }))
    (hguard : (!PQXDH.opkUsedB tr b (dhPk opk)) = true) :
    (compOpkTr tr b opk).Reachable reachability :=
  reach_of_runs (Runs.compromiseOPK hst hguard) (compromiseOPK_reachable hr)

@[expose] def breakDHTr (tr : ExecTrace) : ExecTrace := tr.append (EvP .BrokenDH)
theorem Runs.breakDH (tr : ExecTrace) : Runs PQXDH.breakDH tr () (breakDHTr tr) := Runs.logEvent tr PQXDHEvent.BrokenDH
theorem breakDHTr_reach {tr : ExecTrace} (hr : tr.Reachable reachability) : (breakDHTr tr).Reachable reachability :=
  reach_of_runs (Runs.breakDH tr) (breakDH_reachable hr)

@[expose] def breakKEMTr (tr : ExecTrace) : ExecTrace := tr.append (EvP .BrokenKEM)
theorem Runs.breakKEM (tr : ExecTrace) : Runs PQXDH.breakKEM tr () (breakKEMTr tr) := Runs.logEvent tr PQXDHEvent.BrokenKEM
theorem breakKEMTr_reach {tr : ExecTrace} (hr : tr.Reachable reachability) : (breakKEMTr tr).Reachable reachability :=
  reach_of_runs (Runs.breakKEM tr) (breakKEM_reachable hr)

@[expose] def invertTr (tr : ExecTrace) (sk : Bytes) : ExecTrace := tr.append (NetE sk)
abbrev invertDHTr := invertTr
abbrev invertKEMTr := invertTr

theorem Runs.invertDH {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hbr : PQXDH.brokenDHB tr = true) (hpk : tr.at? pkIdx = some (NetE (dhPk sk))) :
    Runs (PQXDH.invertDH pkIdx) tr tr.length (invertTr tr sk) := by
  have hsk : PQXDH.extractDhSecretKey (X25519.normalizeX25519Key (dhPk sk)) = some sk := by
    rw [normalizeX25519Key_dhPk]; simp only [PQXDH.extractDhSecretKey, dhPk, BytesView.view_pack]
  unfold PQXDH.invertDH
  refine Runs.bind (Runs.requireTracePredicate hbr) (Runs.bind (Runs.receiveMessage hpk) ?_)
  rw [hsk]; exact Runs.sendMessage _ _

theorem invertDH_reach_sk {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hr : tr.Reachable reachability) (hbr : PQXDH.brokenDHB tr = true)
    (hpk : tr.at? pkIdx = some (NetE (dhPk sk))) : (invertTr tr sk).Reachable reachability :=
  reach_of_runs (Runs.invertDH hbr hpk) (invertDH_reachable hr)

theorem Runs.invertKEM {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hbr : PQXDH.brokenKEMB tr = true) (hpk : tr.at? pkIdx = some (NetE (kemPk sk))) :
    Runs (PQXDH.invertKEM pkIdx) tr tr.length (invertTr tr sk) := by
  have hsk : PQKem.invertKemPublicKey (kemPk sk) = some sk := by simp only [PQKem.invertKemPublicKey, kemPk, BytesView.view_pack]
  unfold PQXDH.invertKEM
  refine Runs.bind (Runs.requireTracePredicate hbr) (Runs.bind (Runs.receiveMessage hpk) ?_)
  rw [hsk]
  exact Runs.bind ⟨by dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_mk],
    by dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_mk]⟩ (Runs.sendMessage _ _)

theorem invertKEM_reach_sk {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hr : tr.Reachable reachability) (hbr : PQXDH.brokenKEMB tr = true)
    (hpk : tr.at? pkIdx = some (NetE (kemPk sk))) : (invertTr tr sk).Reachable reachability :=
  reach_of_runs (Runs.invertKEM hbr hpk) (invertKEM_reachable hr)

theorem exposeRk_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeRkTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeRk hst) (exposeKey_reachable hr)
theorem exposeDhs_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeDhsTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeDhs hst) (exposeKey_reachable hr)
theorem exposeCks_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeCksTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeCks hst) (exposeKey_reachable hr)
theorem exposeCkr_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    {pk : Bytes} {c : RecvChain} (hr : tr.Reachable reachability)
    (hst : tr.at? stH = some (StT me st)) (hfind : findRecvChain st.recv pk = some c) :
    (exposeCkrTr tr me st c).Reachable reachability := reach_of_runs (Runs.exposeCkr hst hfind) (exposeKey_reachable hr)
theorem exposeSpqr_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeSpqrTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeSpqr hst) (exposeSpqr_reachable hr)
theorem exposeSkipped_reach {tr : ExecTrace} {skH : Nat} {s : SessionInfo} {pk : Bytes}
    {n : UInt32} {seed : Bytes} {rIdx srcIdx : Nat} (hr : tr.Reachable reachability)
    (hsk : tr.at? skH = some (EvT (.SkippedKeyStored s pk n seed rIdx srcIdx)))
    (hunused : (!TripleRatchet.receiverKeyUsedB tr s seed n rIdx) = true) :
    (exposeSkippedTr tr s seed n rIdx).Reachable reachability := reach_of_runs (Runs.exposeSkipped hsk hunused) (exposeSkipped_reachable hr)

/-! ## Attacker-Knowledge Combinators and Handshake Key Derivations -/

theorem ak_net {tr : ExecTrace} {i : Nat} {b : Bytes} (h : tr.at? i = some (NetE b)) :
    b.AttackerKnows tr := Trace.MessageSentAt_implies_AttackerKnows tr b i (messageSentAt_of_at? h)
theorem ak_lit {tr : ExecTrace} (b : ByteArray) : Bytes.AttackerKnows (literalToBytes b) tr :=
  Literal.attacker_knows_literalToBytes b tr
theorem ak_concat {tr : ExecTrace} {a b : Bytes} (ha : a.AttackerKnows tr) (hb : b.AttackerKnows tr) :
    (concat a b).AttackerKnows tr := Concat.attacker_knows_concat a b tr ha hb
theorem ak_trunc8 {tr : ExecTrace} {a : Bytes} (ha : a.AttackerKnows tr) :
    (Trunc.trunc8 a).AttackerKnows tr := prove Trunc.trunc8.attackerKnowledge _ tr ⟨a, rfl, ha⟩
theorem ak_dhPk {tr : ExecTrace} {sk : Bytes} (hsk : sk.AttackerKnows tr) :
    (dhPk sk).AttackerKnows tr := DiffieHellman.attacker_knows_dhPk sk tr hsk
theorem ak_dh {tr : ExecTrace} {pk sk : Bytes} (hpk : pk.AttackerKnows tr) (hsk : sk.AttackerKnows tr) :
    (DiffieHellman.dh pk sk).AttackerKnows tr := DiffieHellman.attacker_knows_dh pk sk tr hpk hsk
theorem ak_agree {tr : ExecTrace} {skA skB : Bytes} (hpkA : (dhPk skA).AttackerKnows tr) (hskB : skB.AttackerKnows tr) :
    (agree (dhPk skB) skA).AttackerKnows tr := by rw [agree_comm skB skA]; unfold PQXDH.agree; rw [normalizeX25519Key_dhPk]; exact ak_dh hpkA hskB
theorem ak_agree_direct {tr : ExecTrace} {skA skB : Bytes} (hpkB : (dhPk skB).AttackerKnows tr) (hskA : skA.AttackerKnows tr) :
    (agree (dhPk skB) skA).AttackerKnows tr := by unfold PQXDH.agree; rw [normalizeX25519Key_dhPk]; exact ak_dh hpkB hskA
theorem ak_kemPk {tr : ExecTrace} {sk : Bytes} (hsk : sk.AttackerKnows tr) :
    (kemPk sk).AttackerKnows tr := prove PQKem.kemPk.attackerKnowledge _ tr ⟨sk, rfl, hsk⟩
theorem ak_kemEncap_ct {tr : ExecTrace} {pk e : Bytes} (hpk : pk.AttackerKnows tr) (he : e.AttackerKnows tr) :
    (kemEncap pk e).1.AttackerKnows tr := prove PQKem.kemEncapCipher.attackerKnowledge _ tr ⟨pk, e, (kemEncap pk e).2, rfl, hpk, he⟩
theorem ak_kemEncap_ss {tr : ExecTrace} {pk e : Bytes} (hpk : pk.AttackerKnows tr) (he : e.AttackerKnows tr) :
    (kemEncap pk e).2.AttackerKnows tr := prove PQKem.kemEncapSS.attackerKnowledge _ tr ⟨pk, e, (kemEncap pk e).1, rfl, hpk, he⟩
theorem ak_kemDecap_ss {tr : ExecTrace} {sk e : Bytes} (hsk : sk.AttackerKnows tr) (hct : (kemEncap (kemPk sk) e).1.AttackerKnows tr) :
    (kemEncap (kemPk sk) e).2.AttackerKnows tr := prove PQKem.kemDecap.attackerKnowledge _ tr ⟨sk, (kemEncap (kemPk sk) e).1, (kemDecap_kemEncap sk e).symm, hsk, hct⟩
theorem ak_sign {tr : ExecTrace} {sk n m : Bytes} (hsk : sk.AttackerKnows tr) (hn : n.AttackerKnows tr) (hm : m.AttackerKnows tr) :
    (Signature.sign sk n m).AttackerKnows tr := prove Signature.sign.attackerKnowledge _ tr (by rw [DY.Signature.sign.attackerKnowledge_pred]; exact ⟨sk, n, m, rfl, hsk, hn, hm⟩)
theorem ak_hmac {tr : ExecTrace} {k m : Bytes} (hk : k.AttackerKnows tr) (hm : m.AttackerKnows tr) :
    (hmac k m).AttackerKnows tr := KdfExtract.attacker_knows_kdfExtract k m tr hk hm
theorem ak_symEnc {tr : ExecTrace} {k iv m : Bytes} (hk : k.AttackerKnows tr) (hiv : iv.AttackerKnows tr) (hm : m.AttackerKnows tr) :
    (SymEnc.symEnc k iv m).AttackerKnows tr := prove SymEnc.symEnc.attackerKnowledge _ tr ⟨k, iv, m, rfl, hk, hiv, hm⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem ak_spqrInit {tr : ExecTrace} {authKey params : Bytes} (hk : authKey.AttackerKnows tr) (hp : params.AttackerKnows tr) :
    (Spqr.spqrInit authKey params).AttackerKnows tr := prove Spqr.spqrInit.attackerKnowledge _ tr ⟨authKey, params, rfl, hk, hp⟩
set_option synthInstance.maxHeartbeats 100000 in
theorem ak_spqrSendKey {tr : ExecTrace} {st coins : Bytes} (hst : st.AttackerKnows tr) (hc : coins.AttackerKnows tr) :
    (Spqr.spqrSend st coins).2.1.AttackerKnows tr := prove Spqr.spqrSendKey.attackerKnowledge _ tr ⟨st, coins, rfl, hst, hc⟩
set_option synthInstance.maxHeartbeats 100000 in
theorem ak_spqrSendMsg {tr : ExecTrace} {st coins : Bytes} (hst : st.AttackerKnows tr) (hc : coins.AttackerKnows tr) :
    (Spqr.spqrSend st coins).2.2.AttackerKnows tr := prove Spqr.spqrSendMsg.attackerKnowledge _ tr ⟨st, coins, rfl, hst, hc⟩
set_option synthInstance.maxHeartbeats 100000 in
theorem ak_trWireMsg {tr : ExecTrace} (v : UInt8) {rk : Bytes} (n pn : UInt32) {ct pq : Bytes}
    (enc : TrWire.EncodingVariation) (hrk : rk.AttackerKnows tr) (hct : ct.AttackerKnows tr) (hpq : pq.AttackerKnows tr) :
    (TrWire.trWireMsg v rk n pn ct pq enc).AttackerKnows tr :=
  prove TrWire.trWireMsg.attackerKnowledge _ tr ⟨⟨v, rk, n, pn, ct, pq, enc⟩, rfl, hrk, hct, hpq⟩

theorem ak_hkdf1 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr) (hi : info.AttackerKnows tr) :
    (hkdfBlock1 prk info).AttackerKnows tr := ak_hmac hp (ak_concat hi (ak_lit _))
theorem ak_hkdf2 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr) (hi : info.AttackerKnows tr) :
    (hkdfBlock2 prk info).AttackerKnows tr := ak_hmac hp (ak_concat (ak_hkdf1 hp hi) (ak_concat hi (ak_lit _)))
theorem ak_hkdf3 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr) (hi : info.AttackerKnows tr) :
    (hkdfBlock3 prk info).AttackerKnows tr := ak_hmac hp (ak_concat (ak_hkdf2 hp hi) (ak_concat hi (ak_lit _)))
theorem ak_chain_rk {tr : ExecTrace} {rk sk pk : Bytes} (hrk : rk.AttackerKnows tr) (hpk : (dhPk pk).AttackerKnows tr) (hsk : sk.AttackerKnows tr) :
    (createChain rk (dhPk pk) sk).1.AttackerKnows tr := by
  unfold createChain DY.X25519.agree; rw [normalizeX25519Key_dhPk]; exact ak_hkdf1 (ak_hmac hrk (ak_dh hpk hsk)) (ak_lit _)
theorem ak_chain_ck {tr : ExecTrace} {rk sk pk : Bytes} (hrk : rk.AttackerKnows tr) (hpk : (dhPk pk).AttackerKnows tr) (hsk : sk.AttackerKnows tr) :
    (createChain rk (dhPk pk) sk).2.AttackerKnows tr := by
  unfold createChain DY.X25519.agree; rw [normalizeX25519Key_dhPk]; exact ak_hkdf2 (ak_hmac hrk (ak_dh hpk hsk)) (ak_lit _)
theorem ak_chain_rk_comm {tr : ExecTrace} {rk s1 s2 : Bytes} (hrk : rk.AttackerKnows tr) (hpk2 : (dhPk s2).AttackerKnows tr) (hs1 : s1.AttackerKnows tr) :
    (createChain rk (dhPk s1) s2).1.AttackerKnows tr :=
  (congrArg (fun p : Bytes × Bytes => p.1.AttackerKnows tr) (createChain_comm rk s1 s2)).mpr (ak_chain_rk hrk hpk2 hs1)
theorem ak_chain_ck_comm {tr : ExecTrace} {rk s1 s2 : Bytes} (hrk : rk.AttackerKnows tr) (hpk2 : (dhPk s2).AttackerKnows tr) (hs1 : s1.AttackerKnows tr) :
    (createChain rk (dhPk s1) s2).2.AttackerKnows tr :=
  (congrArg (fun p : Bytes × Bytes => p.2.AttackerKnows tr) (createChain_comm rk s1 s2)).mpr (ak_chain_ck hrk hpk2 hs1)
theorem ak_seed {tr : ExecTrace} {ck : Bytes} (hck : ck.AttackerKnows tr) : (kdfCk ck).2.AttackerKnows tr := ak_hmac hck (ak_lit _)

theorem ak_encMsg {tr : ExecTrace} {st : TRState} {coins pq m : Bytes}
    (hcks : st.cks.AttackerKnows tr) (hdhs : (dhPk st.dhs).AttackerKnows tr)
    (hspqr : st.spqr.AttackerKnows tr) (hikS : st.myIk.AttackerKnows tr) (hikR : st.peerIk.AttackerKnows tr)
    (hc : coins.AttackerKnows tr) (hpq : pq.AttackerKnows tr) (hm : m.AttackerKnows tr) :
    (encMsg st coins pq m).AttackerKnows tr := by
  have hpqM := ak_spqrSendMsg hspqr hc
  have hprk := ak_hmac hpq (ak_seed hcks)
  let keys := trMsgKeys pq (kdfCk st.cks).2
  have hct : (SymEnc.symEnc keys.cipherKey keys.iv m).AttackerKnows tr :=
    ak_symEnc (ak_hkdf1 hprk (ak_lit _)) (ak_hkdf3 hprk (ak_lit _)) hm
  have hwire : (trHonestWireMsg (dhPk st.dhs) st.ns st.pn
      (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2).AttackerKnows tr :=
    ak_trWireMsg _ _ _ _ hdhs hct hpqM
  exact ak_concat hwire (ak_trunc8 (ak_hmac (ak_hkdf2 hprk (ak_lit _)) (ak_concat hikS (ak_concat hikR hwire))))

theorem ak_pqxdhIkm {tr : ExecTrace} {dh1 dh2 dh3 ss : Bytes} {dh4 : Option Bytes}
    (h1 : dh1.AttackerKnows tr) (h2 : dh2.AttackerKnows tr) (h3 : dh3.AttackerKnows tr)
    (h4 : match dh4 with | none => True | some d => d.AttackerKnows tr) (hss : ss.AttackerKnows tr) :
    (pqxdhIkm dh1 dh2 dh3 dh4 ss).AttackerKnows tr := by
  cases dh4 with
  | none => exact ak_concat (ak_lit _) (ak_concat h1 (ak_concat h2 (ak_concat h3 hss)))
  | some _ => exact ak_concat (ak_lit _) (ak_concat h1 (ak_concat h2 (ak_concat h3 (ak_concat h4 hss))))

theorem ak_pqxdhKdf_rk {tr : ExecTrace} {ikm : Bytes} (hikm : ikm.AttackerKnows tr) : (pqxdhKdf ikm).rk.AttackerKnows tr := ak_hkdf1 (ak_hmac (ak_lit _) hikm) (ak_lit _)
theorem ak_pqxdhKdf_ck {tr : ExecTrace} {ikm : Bytes} (hikm : ikm.AttackerKnows tr) : (pqxdhKdf ikm).ck.AttackerKnows tr := ak_hkdf2 (ak_hmac (ak_lit _) hikm) (ak_lit _)
theorem ak_pqxdhKdf_pqr {tr : ExecTrace} {ikm : Bytes} (hikm : ikm.AttackerKnows tr) : (pqxdhKdf ikm).pqr.AttackerKnows tr := ak_hkdf3 (ak_hmac (ak_lit _) hikm) (ak_lit _)
theorem ak_pqxdhKdf_block {tr : ExecTrace} {ikm : Bytes} (hikm : ikm.AttackerKnows tr) {k : Bytes} (hk : IsHandshakeBlock (pqxdhKdf ikm) k) : k.AttackerKnows tr := by
  rcases hk with rfl | rfl | rfl
  · exact ak_pqxdhKdf_rk hikm
  · exact ak_pqxdhKdf_ck hikm
  · exact ak_pqxdhKdf_pqr hikm
theorem ak_pqxdhRk {tr : ExecTrace} {dh1 dh2 dh3 ss : Bytes} (h1 : dh1.AttackerKnows tr) (h2 : dh2.AttackerKnows tr) (h3 : dh3.AttackerKnows tr) (hss : ss.AttackerKnows tr) :
    (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 none ss)).rk.AttackerKnows tr := ak_pqxdhKdf_rk (ak_pqxdhIkm h1 h2 h3 trivial hss)
theorem ak_pqxdhCk {tr : ExecTrace} {dh1 dh2 dh3 ss : Bytes} (h1 : dh1.AttackerKnows tr) (h2 : dh2.AttackerKnows tr) (h3 : dh3.AttackerKnows tr) (hss : ss.AttackerKnows tr) :
    (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 none ss)).ck.AttackerKnows tr := ak_pqxdhKdf_ck (ak_pqxdhIkm h1 h2 h3 trivial hss)
theorem ak_pqxdhPqr {tr : ExecTrace} {dh1 dh2 dh3 ss : Bytes} (h1 : dh1.AttackerKnows tr) (h2 : dh2.AttackerKnows tr) (h3 : dh3.AttackerKnows tr) (hss : ss.AttackerKnows tr) :
    (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 none ss)).pqr.AttackerKnows tr := ak_pqxdhKdf_pqr (ak_pqxdhIkm h1 h2 h3 trivial hss)

theorem ak_aliceAgreement_ikm_of_responderSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes}
    (hikA : (dhPk ikA).AttackerKnows tr) (hek : (dhPk ek).AttackerKnows tr)
    (hikB : ikB.AttackerKnows tr) (hspk : spkSk.AttackerKnows tr) (hpq : pqSk.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => sk.AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) :
    (pqxdhIkm (agree (dhPk spkSk) ikA) (agree (dhPk ikB) ek) (agree (dhPk spkSk) ek)
      ((opkSk.map dhPk).map (agree · ek)) (kemEncap (kemPk pqSk) e).2).AttackerKnows tr :=
  ak_pqxdhIkm (ak_agree hikA hspk) (ak_agree hek hikB) (ak_agree hek hspk)
    (by cases opkSk with | none => trivial | some _ => exact ak_agree hek hopk) (ak_kemDecap_ss hpq hct)

theorem ak_aliceAgreement_block_of_responderSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes}
    (hikA : (dhPk ikA).AttackerKnows tr) (hek : (dhPk ek).AttackerKnows tr)
    (hikB : ikB.AttackerKnows tr) (hspk : spkSk.AttackerKnows tr) (hpq : pqSk.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => sk.AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) {k : Bytes}
    (hk : IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkSk) (kemPk pqSk) (opkSk.map dhPk) e).2 k) :
    k.AttackerKnows tr :=
  ak_pqxdhKdf_block (ak_aliceAgreement_ikm_of_responderSecrets hikA hek hikB hspk hpq hopk hct) hk

theorem ak_aliceAgreement_ikm_of_initiatorSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes} (hikA : ikA.AttackerKnows tr) (hek : ek.AttackerKnows tr)
    (hikB : (dhPk ikB).AttackerKnows tr) (hspk : (dhPk spkSk).AttackerKnows tr) (hpq : pqSk.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => (dhPk sk).AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) :
    (pqxdhIkm (agree (dhPk spkSk) ikA) (agree (dhPk ikB) ek) (agree (dhPk spkSk) ek)
      ((opkSk.map dhPk).map (agree · ek)) (kemEncap (kemPk pqSk) e).2).AttackerKnows tr :=
  ak_pqxdhIkm (ak_agree_direct hspk hikA) (ak_agree_direct hikB hek) (ak_agree_direct hspk hek)
    (by cases opkSk with | none => trivial | some _ => exact ak_agree_direct hopk hek) (ak_kemDecap_ss hpq hct)

theorem ak_aliceAgreement_block_of_initiatorSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes} (hikA : ikA.AttackerKnows tr) (hek : ek.AttackerKnows tr)
    (hikB : (dhPk ikB).AttackerKnows tr) (hspk : (dhPk spkSk).AttackerKnows tr) (hpq : pqSk.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => (dhPk sk).AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) {k : Bytes}
    (hk : IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkSk) (kemPk pqSk) (opkSk.map dhPk) e).2 k) :
    k.AttackerKnows tr :=
  ak_pqxdhKdf_block (ak_aliceAgreement_ikm_of_initiatorSecrets hikA hek hikB hspk hpq hopk hct) hk

/-! ## Forged-Bundle `aliceStart` and Forged-Message-0 `bobStart` -/

abbrev advSpkSk : Bytes := lit "adv-spk-secret-key-32-bytes-0001"
abbrev advPqSk : Bytes := lit "adv-pq-secret-key-64-bytes-00001-padding-for-mlkem1024-seed-0001"
abbrev advSpkNonce : Bytes := lit "adv-spk-xeddsa-nonce-64-bytes-01-padding-for-signature-nonce-001"
abbrev advPqNonce : Bytes := lit "adv-pq-xeddsa-nonce-64-bytes-002-padding-for-signature-nonce-002"
abbrev advEkSk : Bytes := lit "adv-ephemeral-ek-32-bytes-000001"
abbrev advEntropy : Bytes := lit "adv-kem-encap-entropy-32-bytes-1"
abbrev advDhsA : Bytes := lit "adv-ratchet-secret-32-bytes-0001"
abbrev advCoins : Bytes := lit "adv-spqr-send-coins-64-bytes-001-padding-for-spqr-encap-coins-01"
abbrev advPlain : Bytes := lit "adv-initial-plaintext-32-bytes-1"

@[expose] def forgedBundlePrefix (tr : ExecTrace) (ikB : Bytes) : ExecTrace :=
  (((tr.append (NetE (dhPk advSpkSk))).append
    (NetE (Signature.sign ikB advSpkNonce (encodeEC (dhPk advSpkSk))))).append
    (NetE (kemPk advPqSk))).append
    (NetE (Signature.sign ikB advPqNonce (encodeKEM (kemPk advPqSk))))

def forgedBundleHandles (tr : ExecTrace) : BundleHandles :=
  let n := tr.length; { spk := n, spkSig := n + 1, pqpk := n + 2, pqpkSig := n + 3, opk := none }

theorem forgedBundlePrefix_reach {tr : ExecTrace} {ikB : Bytes} {ikIdx : Nat} (hr : tr.Reachable reachability)
    (h1 : (tr.append (NetE (dhPk advSpkSk))).at? ikIdx = some (NetE ikB))
    (h3 : (((tr.append (NetE (dhPk advSpkSk))).append
      (NetE (Signature.sign ikB advSpkNonce (encodeEC (dhPk advSpkSk))))).append
      (NetE (kemPk advPqSk))).at? ikIdx = some (NetE ikB)) :
    (forgedBundlePrefix tr ikB).Reachable reachability :=
  sendAttacker_reach (sendAttacker_reach (sendAttacker_reach (sendAttacker_reach hr (ak_dhPk (ak_lit _)))
    (ak_sign (ak_net h1) (ak_lit _) (ak_concat (ak_lit _) (ak_dhPk (ak_lit _))))) (ak_kemPk (ak_lit _)))
    (ak_sign (ak_net h3) (ak_lit _) (ak_concat (ak_lit _) (ak_kemPk (ak_lit _))))

theorem Runs.aliceStart_forged {tr : ExecTrace} {a b : Participant} {idH regB : Nat}
    {ikA ikB : Bytes} {honest : Bool}
    (hid : (forgedBundlePrefix tr ikB).at? idH = some (StP a { kind := .identity, sk := ikA }))
    (hreg : (forgedBundlePrefix tr ikB).at? regB = some (EvP (.IdentityRegistered b (dhPk ikB) (Signature.vk ikB) honest)))
    (hspk : (forgedBundlePrefix tr ikB).at? tr.length = some (NetE (dhPk advSpkSk)))
    (hspkSig : (forgedBundlePrefix tr ikB).at? (tr.length + 1) = some (NetE (Signature.sign ikB advSpkNonce (encodeEC (dhPk advSpkSk)))))
    (hpq : (forgedBundlePrefix tr ikB).at? (tr.length + 2) = some (NetE (kemPk advPqSk)))
    (hpqSig : (forgedBundlePrefix tr ikB).at? (tr.length + 3) = some (NetE (Signature.sign ikB advPqNonce (encodeKEM (kemPk advPqSk))))) :
    Runs (Composed.aliceStart a b idH regB (forgedBundleHandles tr)) (forgedBundlePrefix tr ikB)
      ((forgedBundlePrefix tr ikB).length + 8)
      (aliceTr (forgedBundlePrefix tr ikB) a b ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk)) :=
  Runs.aliceStart hid hreg hspk hspkSig hpq hpqSig (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk advSpkSk)

abbrev forgedBobKeys (ikA ikB spkB pqskB : Bytes) : HandshakeKeys :=
  (aliceAgreement ikA advEkSk (dhPk ikB) (dhPk spkB) (kemPk pqskB) none advEntropy).2
abbrev forgedBobCt (ikA ikB spkB pqskB : Bytes) : Bytes :=
  (aliceAgreement ikA advEkSk (dhPk ikB) (dhPk spkB) (kemPk pqskB) none advEntropy).1

@[expose] def stFakeMsg0 (ikAPk ikBPk spkPk : Bytes) (keys : HandshakeKeys) : TRState :=
  { peer := "bob", myIk := serializedIk ikAPk, peerIk := serializedIk ikBPk,
    rk := (createChain keys.rk spkPk advDhsA).1, dhs := advDhsA,
    cks := (createChain keys.rk spkPk advDhsA).2, ns := 0, pn := 0,
    sid := concat (dhPk advDhsA) keys.rk, initiator := true, rIdx := 1,
    recv := [{ ratchetKey := spkPk, chainKey := keys.ck, index := 0, rIdx := 1 }],
    spqr := Spqr.spqrInit keys.pqr spqrA2B }

@[expose] def forgedSpqrKey (keys : HandshakeKeys) : Bytes := (Spqr.spqrSend (Spqr.spqrInit keys.pqr spqrA2B) advCoins).2.1
@[expose] def forgedSpqrMsg (keys : HandshakeKeys) : Bytes := (Spqr.spqrSend (Spqr.spqrInit keys.pqr spqrA2B) advCoins).2.2
@[expose] def forgedPreKeyStage2 (tr : ExecTrace) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  (tr.append (NetE (dhPk advEkSk))).append (NetE (forgedBobCt ikA ikB spkB pqskB))
@[expose] def forgedPreKeyPrefix (tr : ExecTrace) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  let keys := forgedBobKeys ikA ikB spkB pqskB
  (forgedPreKeyStage2 tr ikA ikB spkB pqskB).append
    (NetE (encMsg (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys) advCoins (forgedSpqrKey keys) advPlain))
def forgedMsgHandles (tr : ExecTrace) : PreKeyMsgHandles := let n := tr.length; { ek := n, ct := n + 1, msg := n + 2 }

theorem ak_forgedBobKeys_ikm {tr : ExecTrace} {ikA ikB spkB pqskB : Bytes}
    (hdh1 : (agree (dhPk spkB) ikA).AttackerKnows tr) (hikB : (dhPk ikB).AttackerKnows tr)
    (hspk : (dhPk spkB).AttackerKnows tr) (hpq : (kemPk pqskB).AttackerKnows tr) :
    (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) advEkSk) (agree (dhPk spkB) advEkSk)
      none (kemEncap (kemPk pqskB) advEntropy).2).AttackerKnows tr :=
  ak_pqxdhIkm hdh1 (ak_agree_direct hikB (ak_lit _)) (ak_agree_direct hspk (ak_lit _)) trivial (ak_kemEncap_ss hpq (ak_lit _))

theorem ak_forgedBobKeys_block {tr : ExecTrace} {ikA ikB spkB pqskB : Bytes}
    (hdh1 : (agree (dhPk spkB) ikA).AttackerKnows tr) (hikB : (dhPk ikB).AttackerKnows tr)
    (hspk : (dhPk spkB).AttackerKnows tr) (hpq : (kemPk pqskB).AttackerKnows tr)
    {k : Bytes} (hk : IsHandshakeBlock (forgedBobKeys ikA ikB spkB pqskB) k) : k.AttackerKnows tr :=
  ak_pqxdhKdf_block (ak_forgedBobKeys_ikm hdh1 hikB hspk hpq) hk

theorem forgedPreKeyPrefix_reach {tr : ExecTrace} {ikA ikB spkB pqskB : Bytes}
    {pqIdx ikAIdx ikBIdx spkIdx : Nat} (hr : tr.Reachable reachability)
    (hpq1 : (tr.append (NetE (dhPk advEkSk))).at? pqIdx = some (NetE (kemPk pqskB)))
    (hdh1 : (agree (dhPk spkB) ikA).AttackerKnows (forgedPreKeyStage2 tr ikA ikB spkB pqskB))
    (hikA2 : (forgedPreKeyStage2 tr ikA ikB spkB pqskB).at? ikAIdx = some (NetE (dhPk ikA)))
    (hikB2 : (forgedPreKeyStage2 tr ikA ikB spkB pqskB).at? ikBIdx = some (NetE (dhPk ikB)))
    (hspk2 : (forgedPreKeyStage2 tr ikA ikB spkB pqskB).at? spkIdx = some (NetE (dhPk spkB)))
    (hpq2 : (forgedPreKeyStage2 tr ikA ikB spkB pqskB).at? pqIdx = some (NetE (kemPk pqskB))) :
    (forgedPreKeyPrefix tr ikA ikB spkB pqskB).Reachable reachability := by
  have hikm := ak_forgedBobKeys_ikm hdh1 (ak_net hikB2) (ak_net hspk2) (ak_net hpq2)
  let keys := forgedBobKeys ikA ikB spkB pqskB
  let st := stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys
  have hspqr : st.spqr.AttackerKnows (forgedPreKeyStage2 tr ikA ikB spkB pqskB) :=
    ak_spqrInit (ak_pqxdhKdf_pqr hikm) (ak_lit _)
  exact sendAttacker_reach (sendAttacker_reach (sendAttacker_reach hr (ak_dhPk (ak_lit _)))
    (ak_kemEncap_ct (ak_net hpq1) (ak_lit _)))
    (ak_encMsg (ak_chain_ck (ak_pqxdhKdf_rk hikm) (ak_net hspk2) (ak_lit _)) (ak_dhPk (ak_lit _)) hspqr
      (ak_concat (ak_lit _) (ak_net hikA2)) (ak_concat (ak_lit _) (ak_net hikB2))
      (ak_lit _) (ak_spqrSendKey hspqr (ak_lit _)) (ak_lit _))

@[expose] def forgedBobStartTr (trPre : ExecTrace) (b a : Participant) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  let keys := forgedBobKeys ikA ikB spkB pqskB
  let stS := stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys
  let pqKey := forgedSpqrKey keys; let pqm := forgedSpqrMsg keys
  let sig := encSig stS advCoins pqKey advPlain
  let stB00 := bobSt0 a ikB spkB (dhPk ikA) keys sig
  let st' := (ratchetState stB00 (dhPk advDhsA) (rnd trPre.length 32)).1
  let c := (ratchetState stB00 (dhPk advDhsA) (rnd trPre.length 32)).2
  let c' : RecvChain := { c with chainKey := (kdfCk c.chainKey).1, index := 1 }
  let stOut : TRState := { st' with recv := [c'], spqr := recvSt (Spqr.spqrInit keys.pqr spqrB2A) pqm }
  let o := bobOut ikB spkB pqskB (dhPk ikA) (dhPk advEkSk) (forgedBobCt ikA ikB spkB pqskB) keys
  let tr1 := (trPre.append (RndE 32)).append (NetE pqKey)
  let tr5 := (((tr1.append (EvP (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
      (EvT (.DHRatchet b st'.peer (dhPk advDhsA) (dhPk st'.dhs)))).append
      (EvT (.HonestDH (st'.sessionInfo b) st'.dhs (st'.rIdx - 2)))).append
      (EvC (.HandshakeSession (st'.sessionInfo b) tr1.length))
  ((tr5.append (EvT (.Received b st'.peer (dhPk advDhsA) 0 advPlain))).append
    (EvT (.MessageKey (st'.sessionInfo b) .receiver (kdfCk c.chainKey).2 pqKey 0 c.rIdx (tr5.length + 2)))).append
    (StT b stOut)

theorem Runs.bobStart_forged {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {ikA ikB spkB pqskB : Bytes} {honest : Bool}
    (hik : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? kh.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? kh.spk = some (StP b { kind := .signedPrekey, sk := spkB }))
    (hpqk : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? kh.pqspk = some (StP b { kind := .pqPrekey, sk := pqskB }))
    (hopk : kh.opk = none)
    (hreg : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? regA = some (EvP (.IdentityRegistered a (dhPk ikA) (Signature.vk ikA) honest)))
    (hek : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? tr.length = some (NetE (dhPk advEkSk)))
    (hct : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? (tr.length + 1) = some (NetE (forgedBobCt ikA ikB spkB pqskB)))
    (hmsg : (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? (tr.length + 2) =
      some (NetE (encMsg (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) (forgedBobKeys ikA ikB spkB pqskB))
        advCoins (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB)) advPlain)))
    (hpq : (((forgedPreKeyPrefix tr ikA ikB spkB pqskB).append (RndE 32)).append
      (NetE (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB)))).at? (tr.length + 4) =
      some (NetE (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB)))) :
    Runs (Composed.bobStart b a kh regA (forgedMsgHandles tr) (tr.length + 4) 1)
      (forgedPreKeyPrefix tr ikA ikB spkB pqskB)
      ((forgedPreKeyPrefix tr ikA ikB spkB pqskB).length + 8)
      (forgedBobStartTr (forgedPreKeyPrefix tr ikA ikB spkB pqskB) b a ikA ikB spkB pqskB) := by
  let keys := forgedBobKeys ikA ikB spkB pqskB
  let stS := stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys
  let pqKey := forgedSpqrKey keys; let pqm := forgedSpqrMsg keys
  let sig := encSig stS advCoins pqKey advPlain
  let stB00 := bobSt0 a ikB spkB (dhPk ikA) keys sig
  let st' := (ratchetState stB00 (dhPk advDhsA) (rnd (forgedPreKeyPrefix tr ikA ikB spkB pqskB).length 32)).1
  let c := (ratchetState stB00 (dhPk advDhsA) (rnd (forgedPreKeyPrefix tr ikA ikB spkB pqskB).length 32)).2
  let c' : RecvChain := { c with chainKey := (kdfCk c.chainKey).1, index := 1 }
  let stOut : TRState := { st' with recv := [c'], spqr := recvSt (Spqr.spqrInit keys.pqr spqrB2A) pqm }
  have hseed : (kdfCk stS.cks).2 = (kdfCk c.chainKey).2 := by
    show (kdfCk (createChain keys.rk (dhPk spkB) advDhsA).2).2 = (kdfCk (createChain keys.rk (dhPk advDhsA) spkB).2).2
    rw [createChain_comm keys.rk advDhsA spkB]
  exact runs_cast (Runs.bobStart (keys := keys) (msg := sig) (t := encMsg stS advCoins pqKey advPlain)
    (st' := st') (c := c) (c' := c') (seed := (kdfCk c.chainKey).2) (pq := pqKey) (m := advPlain)
    hik hspk hpqk hopk hreg hek hct (isCanonicalKey_dhPk advEkSk) (bobAgreement_honest ikA advEkSk ikB spkB pqskB advEntropy)
    hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk advDhsA) rfl rfl
    (spqrRecv_init_agree keys.pqr advCoins pqm .b2a (bytesToLiteral_spqrSendMsg _ _)) hpq
    (mac_ok hseed rfl rfl) (dec_ok hseed) (stOut := stOut)
    (by simp [setRecvChain, st', ratchetState, c', c, stB00, bobSt0, maxReceiverChains, stOut]))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dy_trace_simp)
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [forgedBobStartTr]; dy_trace_simp; rfl)

/-! ## Event-Filtering Helpers and Concrete Witness Traces -/

abbrev isCompIK : PQXDHEvent → Bool := fun | .CompromisedIK .. => true | _ => false
abbrev isCompIkOf (p : Participant) : PQXDHEvent → Bool := fun | .CompromisedIK p' _ => p' == p | _ => false
abbrev isCompSPK : PQXDHEvent → Bool := fun | .CompromisedSPK .. => true | _ => false
abbrev isCompPQ : PQXDHEvent → Bool := fun | .CompromisedPQSPK .. => true | _ => false
abbrev isCompOPK : PQXDHEvent → Bool := fun | .CompromisedOPK .. => true | _ => false
abbrev isBrokenDH : PQXDHEvent → Bool := fun | .BrokenDH => true | _ => false
abbrev isBrokenKEM : PQXDHEvent → Bool := fun | .BrokenKEM => true | _ => false

@[expose] def isAnyTRExposure : TREvent → Bool
  | .ExposedDHs .. | .ExposedRK .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. | .ExposedSpqr .. => true
  | _ => false

@[expose] def trEvIdx (tr : ExecTrace) (p : TREvent → Bool) : List Nat := evIdxOf TREvent tr p

theorem mem_trEvIdx {tr : ExecTrace} {p : TREvent → Bool} {e : TREvent} {i : Nat}
    (h : tr.EventLoggedAt e i) (hp : p e = true) : i ∈ trEvIdx tr p := mem_evIdxOf h hp

theorem not_tr_logged {tr : ExecTrace} {p : TREvent → Bool} (hidx : trEvIdx tr p = [])
    {e : TREvent} (hp : p e = true) : ¬ tr.EventLogged e := not_logged_of_evIdxOf hidx hp

theorem not_sessionStateExposed_of_no_trExposure {tr : ExecTrace}
    (hidx : trEvIdx tr isAnyTRExposure = []) (keys : HandshakeKeys) (k : Bytes) :
    ¬ SessionStateExposed tr keys k := by
  rintro ⟨s, j, _, _, ⟨_, sp, r, h⟩ | ⟨_, n, r, h⟩ | ⟨_, n, r, h⟩ | ⟨_, r, h⟩⟩
  · exact not_tr_logged hidx (e := .ExposedSpqr s sp r) rfl h
  · exact not_tr_logged hidx (e := .ExposedCKr s keys.ck n r) rfl h
  · exact not_tr_logged hidx (e := .ExposedCKs s keys.ck n r) rfl h
  · exact not_tr_logged hidx (e := .ExposedRK s keys.rk r) rfl h

theorem logged_after_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {i k : Nat} (hidx : evIdx tr p = [k]) (hp : p e = true)
    (hik : i < k) : ∀ j, tr.EventLoggedAt e j → i < j := by
  intro j hj; have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_loggedBefore_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {i k : Nat} (hidx : evIdx tr p = [k]) (hp : p e = true)
    (hik : i ≤ k) : ¬ LoggedBefore e i tr := by
  rintro ⟨j, hj, hlt⟩; have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_loggedBefore_of_none {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {i : Nat} (hidx : evIdx tr p = []) (hp : p e = true) :
    ¬ LoggedBefore e i tr := fun ⟨j, hj, _⟩ => not_logged hidx hp ⟨j, hj⟩

/-! ### Shared Index, Prefix, and Parametric Witness Helpers -/

theorem trEvIdx_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes) :
    trEvIdx (encTr tr me stH st pq) isAnyTRExposure = trEvIdx tr isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [encTr]; dy_ev_peel; rfl

theorem trEvIdx_aliceTrOpt (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) :
    trEvIdx (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) isAnyTRExposure = trEvIdx tr isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [aliceTrOpt]; dy_ev_peel; rfl

theorem trEvIdx_t4 : trEvIdx t4 isAnyTRExposure = [] := by
  change evIdxOf TREvent t4 isAnyTRExposure = []
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil TREvent _

theorem trEvIdx_t5 : trEvIdx t5 isAnyTRExposure = [] := by
  dsimp only [t5, aliceTr]; rw [trEvIdx_aliceTrOpt]; exact trEvIdx_t4

theorem trEvIdx_t8 : trEvIdx t8 isAnyTRExposure = [] := by
  change evIdxOf TREvent t8 isAnyTRExposure = []
  dsimp only [t8]; dy_ev_peel
  dsimp only [t7, t6]; exact (trEvIdx_encTr _ _ _ _ _).trans ((trEvIdx_encTr _ _ _ _ _).trans trEvIdx_t5)

theorem evIdx_t4_comp : evIdx t4 isCompromise = [] :=
  evIdx_t4_false isCompromise (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem evIdx_t5_comp : evIdx t5 isCompromise = [] := by
  change evIdxOf PQXDHEvent t5 isCompromise = []
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; exact evIdx_t4_comp

theorem evIdx_t8_comp : evIdx t8 isCompromise = [] := by
  change evIdxOf PQXDHEvent t8 isCompromise = []
  dsimp only [t8]; dy_ev_peel; dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]; exact evIdx_t5_comp

private theorem evIdx_append_ev_net (tr : ExecTrace) (ev : PQXDHEvent) (x : Bytes) (p : PQXDHEvent → Bool) (hp : p ev = true) :
    evIdx ((tr.append (EvP ev)).append (NetE x)) p = evIdx tr p ++ [tr.length] := by
  change evIdxOf PQXDHEvent _ _ = _; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, hp]; rfl

private theorem evIdx_append_net (tr : ExecTrace) (x : Bytes) (p : PQXDHEvent → Bool) :
    evIdx (tr.append (NetE x)) p = evIdx tr p := evIdxOf_append_non _ _ _ rfl

private theorem evIdxOf_t4_comp : evIdxOf PQXDHEvent t4 isCompromise = [] := evIdx_t4_comp

private theorem evIdx_forgedBobStartTr_false (trPre : ExecTrace) (b a : Participant) (ikA ikB spkB pqskB : Bytes) (p : PQXDHEvent → Bool)
    (hp : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks', p (.BobDone b a ikB' ikA' spk' pq' opk' ek' ct' ks') = false) :
    evIdx (forgedBobStartTr trPre b a ikA ikB spkB pqskB) p = evIdx trPre p := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [forgedBobStartTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hp _ _ _ _ _ _ _ _)]; dy_ev_peel; rfl

private theorem trEvIdx_forgedBobStartTr (trPre : ExecTrace) (b a : Participant) (ikA ikB spkB pqskB : Bytes) :
    trEvIdx (forgedBobStartTr trPre b a ikA ikB spkB pqskB) isAnyTRExposure = trEvIdx trPre isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [forgedBobStartTr]; dy_ev_peel; rfl

private theorem at?_idx_eq {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i j : Nat} {x : E}
    (h : tr.at? i = some x) (hij : i = j) : tr.at? j = some x := hij ▸ h

private theorem eventLoggedAt_idx_eq {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev : Ev} {i j : Nat} (h : tr.EventLoggedAt ev i) (hij : i = j) :
    tr.EventLoggedAt ev j := hij ▸ h

private theorem aliceTrOpt_facts (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) :
    let o := aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 3) = some (NetE o.ek) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 4) = some (NetE o.ct) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).EventLoggedAt
      (PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) (tr.length + 5) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 8) =
      some (StT a (aliceSt b o (rnd (tr.length + 2) 32))) := by
  dsimp only [aliceTrOpt]; refine ⟨by dy_at [], by dy_at [], eventLoggedAt_of_at? (by dy_at []), by dy_at []⟩

private theorem forgedBundle_entries (tr : ExecTrace) (ikB : Bytes) : tr ≤ forgedBundlePrefix tr ikB ∧
    (forgedBundlePrefix tr ikB).at? tr.length = some (NetE (dhPk advSpkSk)) ∧
    (forgedBundlePrefix tr ikB).at? (tr.length + 1) = some (NetE (Signature.sign ikB advSpkNonce (encodeEC (dhPk advSpkSk)))) ∧
    (forgedBundlePrefix tr ikB).at? (tr.length + 2) = some (NetE (kemPk advPqSk)) ∧
    (forgedBundlePrefix tr ikB).at? (tr.length + 3) = some (NetE (Signature.sign ikB advPqNonce (encodeKEM (kemPk advPqSk)))) := by
  dsimp only [forgedBundlePrefix]; exact ⟨by dy_le, by dy_at [], by dy_at [], by dy_at [], by dy_at []⟩

private theorem forgedPreKey_entries (tr : ExecTrace) (ikA ikB spkB pqskB : Bytes) :
    tr ≤ forgedPreKeyStage2 tr ikA ikB spkB pqskB ∧
    forgedPreKeyStage2 tr ikA ikB spkB pqskB ≤ forgedPreKeyPrefix tr ikA ikB spkB pqskB ∧
    (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? tr.length = some (NetE (dhPk advEkSk)) ∧
    (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? (tr.length + 1) = some (NetE (forgedBobCt ikA ikB spkB pqskB)) ∧
    (forgedPreKeyPrefix tr ikA ikB spkB pqskB).at? (tr.length + 2) =
      some (NetE (encMsg (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) (forgedBobKeys ikA ikB spkB pqskB))
        advCoins (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB)) advPlain)) ∧
    (((forgedPreKeyPrefix tr ikA ikB spkB pqskB).append (RndE 32)).append
      (NetE (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB)))).at? (tr.length + 4) =
      some (NetE (forgedSpqrKey (forgedBobKeys ikA ikB spkB pqskB))) := by
  dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]
  exact ⟨by dy_le, Trace.append_le _ _, by dy_at [], by dy_at [], by dy_at [], by dy_at []⟩

private theorem forgedBobStartTr_done_at (trPre : ExecTrace) (b a : Participant) (ikA ikB spkB pqskB : Bytes)
    {i : Nat} (hi : trPre.length + 2 = i) :
    (forgedBobStartTr trPre b a ikA ikB spkB pqskB).EventLoggedAt
      (PQXDHEvent.BobDone b a (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB)
        none (dhPk advEkSk) (forgedBobCt ikA ikB spkB pqskB) (forgedBobKeys ikA ikB spkB pqskB)) i := by
  subst hi; dsimp only [forgedBobStartTr, bobOut]; exact eventLoggedAt_of_at? (by dy_at [])

private theorem t4_le_t5 : t4 ≤ t5 := aliceTrOpt_le _ _ _ _ _ _ _ _
private theorem t5_ek_at : t5.at? 25 = some (NetE (dhPk (rnd t4.length 32))) := by
  have h := (aliceTrOpt_facts t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none).1; rwa [t4_length] at h
private theorem t5_ct_at : t5.at? 26 = some (NetE (kemEncap (kemPk pqskB) (rnd (t4.length + 1) 32)).1) := by
  have h := (aliceTrOpt_facts t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none).2.1; rwa [t4_length] at h

/-- Parametric reachability & key-knowledge for forged-bundle Alice witnesses (`trIKB`, `trBrokenDHA`). -/
private theorem forgedBundle_alice_core {base : ExecTrace} (hr : base.Reachable reachability)
    (h4 : t4 ≤ base) (hik : base.at? 23 = some (NetE ikB)) :
    let pre := forgedBundlePrefix base ikB
    let tr := aliceTr pre "alice" "bob" ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk)
    tr.Reachable reachability ∧
    ∀ {k}, IsHandshakeBlock (aliceOut pre ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk)).keys k → k.AttackerKnows tr := by
  obtain ⟨_, ha4, hb6, _, _, _, _, _, _, _⟩ := t4_facts
  obtain ⟨hleF, hspk, hspkSig, hpq, hpqSig⟩ := forgedBundle_entries base ikB
  have h4_pre : t4 ≤ forgedBundlePrefix base ikB := Trace.le_trans _ _ _ h4 hleF
  have rf := forgedBundlePrefix_reach (ikIdx := 23) hr (at?_mono (Trace.append_le _ _) hik) (at?_mono (by dy_le) hik)
  refine ⟨reach_of_runs (Runs.aliceStart_forged (idH := 4) (regB := 6) (honest := true)
    (at?_mono h4_pre ha4) (at?_mono h4_pre hb6) hspk hspkSig hpq hpqSig) (aliceStart_reachable rf), fun hk => ?_⟩
  have hb_tr : base ≤ aliceTr (forgedBundlePrefix base ikB) "alice" "bob" ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk) :=
    Trace.le_trans _ _ _ hleF (aliceTrOpt_le _ _ _ _ _ _ _ _)
  have af := aliceTrOpt_facts (forgedBundlePrefix base ikB) "alice" "bob" ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk) none
  exact ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
    (ak_net (at?_mono (Trace.le_trans _ _ _ h4 hb_tr) t4_ikA_at)) (ak_net af.1) (ak_net (at?_mono hb_tr hik))
    (ak_lit _) (ak_lit _) trivial (ak_net af.2.1) hk

/-- Parametric reachability & key-knowledge for forged-prekey Bob witnesses (`trIKA`, `trSPKB`, `trBrokenDHB`). -/
private theorem forgedPreKey_bob_core {base : ExecTrace} (hr : base.Reachable reachability) (h4 : t4 ≤ base)
    (hdh1 : (agree (dhPk spkB) ikA).AttackerKnows (forgedPreKeyStage2 base ikA ikB spkB pqskB))
    (hdh1_tr : (agree (dhPk spkB) ikA).AttackerKnows (forgedBobStartTr (forgedPreKeyPrefix base ikA ikB spkB pqskB) "bob" "alice" ikA ikB spkB pqskB)) :
    let pre := forgedPreKeyPrefix base ikA ikB spkB pqskB
    let tr := forgedBobStartTr pre "bob" "alice" ikA ikB spkB pqskB
    tr.Reachable reachability ∧ ∀ {k}, IsHandshakeBlock (forgedBobKeys ikA ikB spkB pqskB) k → k.AttackerKnows tr := by
  obtain ⟨ha1, _, _, hb9, hs13, hs14, _, hp19, hp20, _⟩ := t4_facts
  obtain ⟨hleS2, hlePre, hek, hct, hmsg, hpq⟩ := forgedPreKey_entries base ikA ikB spkB pqskB
  have h4_s2 : t4 ≤ forgedPreKeyStage2 base ikA ikB spkB pqskB := Trace.le_trans _ _ _ h4 hleS2
  have h4_pre : t4 ≤ forgedPreKeyPrefix base ikA ikB spkB pqskB := Trace.le_trans _ _ _ h4_s2 hlePre
  have rf := forgedPreKeyPrefix_reach (pqIdx := 20) (ikAIdx := 2) (ikBIdx := 7) (spkIdx := 14) hr
    (at?_mono (le_append_of_le h4 _) hp20) hdh1
    (at?_mono h4_s2 t4_ikA_at) (at?_mono h4_s2 t4_ikB_at) (at?_mono h4_s2 hs14) (at?_mono h4_s2 hp20)
  have h4_tr : t4 ≤ forgedBobStartTr (forgedPreKeyPrefix base ikA ikB spkB pqskB) "bob" "alice" ikA ikB spkB pqskB :=
    Trace.le_trans _ _ _ h4_pre (by dsimp only [forgedBobStartTr]; dy_le)
  exact ⟨reach_of_runs (Runs.bobStart_forged (kh := kh1) (regA := 1) (honest := true)
    (at?_mono h4_pre hb9) (at?_mono h4_pre hs13) (at?_mono h4_pre hp19) rfl (at?_mono h4_pre ha1) hek hct hmsg hpq) (bobStart_reachable rf),
    fun hk => ak_forgedBobKeys_block hdh1_tr (ak_net (at?_mono h4_tr t4_ikB_at)) (ak_net (at?_mono h4_tr hs14)) (ak_net (at?_mono h4_tr hp20)) hk⟩

/-- Parametric reachability & key-knowledge for `(compPqTr / invertTr (breakKEMTr)) (compSpkTr (compIkTr base))`. -/
private theorem respComp_pq_core {base : ExecTrace} (hr : base.Reachable reachability) (h4 : t4 ≤ base) :
    (compPqTr (compSpkTr (compIkTr base "bob" ikB) "bob" spkB) "bob" pqskB).Reachable reachability := by
  obtain ⟨_, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have r1 := compIkTr_reach (idx := 9) hr (at?_mono h4 hb9)
  have r2 := compSpkTr_reach (idx := 13) r1 (at?_mono (le_append2 h4 _ _) hs13)
  exact compPqTr_reach (idx := 19) r2 (at?_mono (le_append2 (le_append2 h4 _ _) _ _) hp19)

private theorem respComp_kem_core {base : ExecTrace} (hr : base.Reachable reachability) (h4 : t4 ≤ base) :
    (invertTr (breakKEMTr (compSpkTr (compIkTr base "bob" ikB) "bob" spkB)) pqskB).Reachable reachability := by
  obtain ⟨_, _, _, hb9, hs13, _, _, _, hp20, _⟩ := t4_facts
  have r1 := compIkTr_reach (idx := 9) hr (at?_mono h4 hb9)
  have r2 := compSpkTr_reach (idx := 13) r1 (at?_mono (le_append2 h4 _ _) hs13)
  exact invertKEM_reach_sk (pkIdx := 20) (breakKEMTr_reach r2) (someEventB_of_at? (Trace.at?_append _ _) rfl)
    (at?_mono (le_append_of_le (le_append2 (le_append2 h4 _ _) _ _) _) hp20)

private theorem respComp_knows {base : ExecTrace} {ek e : Bytes} {opkSk : Option Bytes}
    {tr : ExecTrace} (h4 : t4 ≤ tr) (hek : (dhPk ek).AttackerKnows tr)
    (hct : (kemEncap (kemPk pqskB) e).1.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => sk.AttackerKnows tr)
    (hstep : tr = compPqTr (compSpkTr (compIkTr base "bob" ikB) "bob" spkB) "bob" pqskB ∨
             tr = invertTr (breakKEMTr (compSpkTr (compIkTr base "bob" ikB) "bob" spkB)) pqskB)
    {k : Bytes} (hk : IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkB) (kemPk pqskB) (opkSk.map dhPk) e).2 k) :
    k.AttackerKnows tr := by
  rcases hstep with rfl | rfl <;>
    exact ak_aliceAgreement_block_of_responderSecrets (opkSk := opkSk) (ak_net (at?_mono h4 t4_ikA_at)) hek
      (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl)))
      (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl)))
      (ak_net (append2_snd_at _ _ _ rfl)) hopk hct hk

abbrev advIkA : Bytes := ikA
abbrev advIkB : Bytes := ikB
abbrev advSpkB : Bytes := spkB
abbrev advPqskB : Bytes := pqskB
abbrev advSetup1 : ExecTrace := t1
abbrev advSetup2 : ExecTrace := t2
abbrev advSetup3 : ExecTrace := t3
abbrev advSetup : ExecTrace := t4
abbrev advBh : BundleHandles := bh1
abbrev advKh : BobKeyHandles := kh1
abbrev advSetup_reach : advSetup.Reachable reachability := t4_reach

/-! ### Witness Traces `trIKB` and `trBrokenDHA` -/

@[expose] def trIKB_pre : ExecTrace := forgedBundlePrefix (compIkTr advSetup "bob" advIkB) advIkB
@[expose] def trIKB : ExecTrace := aliceTr trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
abbrev trIKB_out : AliceHandshakeOut := aliceOut trIKB_pre advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)

theorem trIKB_reach : trIKB.Reachable reachability :=
  (forgedBundle_alice_core (compIkTr_reach (idx := 9) advSetup_reach t4_facts.2.2.2.1) (by dsimp only [compIkTr]; dy_le)
    (append2_snd_at _ _ _ (by rw [t4_length]))).1
theorem trIKB_aliceDone :
    trIKB.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 :=
  eventLoggedAt_idx_eq (aliceTrOpt_facts trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) none).2.2.1
    (by dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length])
theorem trIKB_compIK : trIKB.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk advIkB)) 22 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ (forgedBundle_entries _ _).1 (aliceTrOpt_le _ _ _ _ _ _ _ _)) (append2_ev_at _ _ _ t4_length)
theorem trIKB_compromise_indices : evIdx trIKB isCompromise = [22] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKB, aliceTr, trIKB_pre, forgedBundlePrefix]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  dsimp only [compIkTr, advSetup]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp, t4_length]; rfl
theorem trIKB_trExposure_indices : trEvIdx trIKB isAnyTRExposure = [] := by
  dsimp only [trIKB, aliceTr, trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]
  rw [trEvIdx_aliceTrOpt]; change evIdxOf TREvent _ _ = _; dy_ev_peel; exact trEvIdx_t4
theorem trIKB_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trIKB trIKB_out.keys k :=
  not_sessionStateExposed_of_no_trExposure trIKB_trExposure_indices _ k
theorem trIKB_knows_block {k : Bytes} (hk : IsHandshakeBlock trIKB_out.keys k) : k.AttackerKnows trIKB :=
  (forgedBundle_alice_core (compIkTr_reach (idx := 9) advSetup_reach t4_facts.2.2.2.1) (by dsimp only [compIkTr]; dy_le)
    (append2_snd_at _ _ _ (by rw [t4_length]))).2 hk

@[expose] def trBrokenDHA_pre : ExecTrace := forgedBundlePrefix (invertTr (breakDHTr advSetup) advIkB) advIkB
@[expose] def trBrokenDHA : ExecTrace := aliceTr trBrokenDHA_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
abbrev trBrokenDHA_out : AliceHandshakeOut := aliceOut trBrokenDHA_pre advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)

private theorem trBrokenDHA_base_reach : (invertTr (breakDHTr advSetup) advIkB).Reachable reachability :=
  invertDH_reach_sk (pkIdx := 7) (breakDHTr_reach advSetup_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) t4_ikB_at)

theorem trBrokenDHA_reach : trBrokenDHA.Reachable reachability :=
  (forgedBundle_alice_core trBrokenDHA_base_reach (by dsimp only [invertTr, breakDHTr]; dy_le) (append2_snd_at _ _ _ (by rw [t4_length]))).1
theorem trBrokenDHA_aliceDone :
    trBrokenDHA.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) none trBrokenDHA_out.ek trBrokenDHA_out.ct trBrokenDHA_out.keys) 33 :=
  eventLoggedAt_idx_eq (aliceTrOpt_facts trBrokenDHA_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) none).2.2.1
    (by dsimp only [trBrokenDHA_pre, forgedBundlePrefix, invertTr, breakDHTr, advSetup]; simp only [dylean_trace_simps, t4_length])
theorem trBrokenDHA_brokenDH : trBrokenDHA.EventLoggedAt PQXDHEvent.BrokenDH 22 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.le_trans _ _ _ (forgedBundle_entries _ _).1 (aliceTrOpt_le _ _ _ _ _ _ _ _))) (append1_ev_at _ _ t4_length)
theorem trBrokenDHA_compromise_indices : evIdx trBrokenDHA isCompromise = [22] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trBrokenDHA, aliceTr, trBrokenDHA_pre, forgedBundlePrefix]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  dsimp only [invertTr, breakDHTr, advSetup]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp, t4_length]; rfl
theorem trBrokenDHA_trExposure_indices : trEvIdx trBrokenDHA isAnyTRExposure = [] := by
  dsimp only [trBrokenDHA, aliceTr, trBrokenDHA_pre, forgedBundlePrefix, invertTr, breakDHTr, advSetup]
  rw [trEvIdx_aliceTrOpt]; change evIdxOf TREvent _ _ = _; dy_ev_peel; exact trEvIdx_t4
theorem trBrokenDHA_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trBrokenDHA trBrokenDHA_out.keys k :=
  not_sessionStateExposed_of_no_trExposure trBrokenDHA_trExposure_indices _ k
theorem trBrokenDHA_knows_block {k : Bytes} (hk : IsHandshakeBlock trBrokenDHA_out.keys k) : k.AttackerKnows trBrokenDHA :=
  (forgedBundle_alice_core trBrokenDHA_base_reach (by dsimp only [invertTr, breakDHTr]; dy_le) (append2_snd_at _ _ _ (by rw [t4_length]))).2 hk

/-! ### Witness Traces `trIKA`, `trSPKB`, and `trBrokenDHB` -/

abbrev advForgedBobKeys : HandshakeKeys := forgedBobKeys advIkA advIkB advSpkB advPqskB
abbrev advForgedBobCt : Bytes := forgedBobCt advIkA advIkB advSpkB advPqskB

@[expose] def trIKA_pre : ExecTrace := forgedPreKeyPrefix (compIkTr advSetup "alice" advIkA) advIkA advIkB advSpkB advPqskB
@[expose] def trIKA : ExecTrace := forgedBobStartTr trIKA_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

private theorem trIKA_core : trIKA.Reachable reachability ∧ ∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trIKA := by
  have h4c : t4 ≤ compIkTr advSetup "alice" advIkA := by dsimp only [compIkTr]; dy_le
  have hle := (forgedPreKey_entries (compIkTr advSetup "alice" advIkA) advIkA advIkB advSpkB advPqskB).1
  have hc_tr : compIkTr advSetup "alice" advIkA ≤ trIKA :=
    Trace.le_trans _ _ _ (Trace.le_trans _ _ _ hle (Trace.append_le _ _)) (by dsimp only [trIKA, forgedBobStartTr]; dy_le)
  exact forgedPreKey_bob_core (compIkTr_reach (idx := 4) advSetup_reach t4_facts.2.1) h4c
    (ak_agree_direct (ak_net (at?_mono (Trace.le_trans _ _ _ h4c hle) t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))
    (ak_agree_direct (ak_net (at?_mono (Trace.le_trans _ _ _ h4c hc_tr) t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hc_tr (append2_snd_at _ _ _ rfl))))

theorem trIKA_reach : trIKA.Reachable reachability := trIKA_core.1
theorem trIKA_bobDone :
    trIKA.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA) (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 :=
  forgedBobStartTr_done_at _ _ _ _ _ _ _ (by dsimp only [trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length])
theorem trIKA_compIK : trIKA.EventLoggedAt (PQXDHEvent.CompromisedIK "alice" (dhPk advIkA)) 22 :=
  eventLoggedAt_mono (by dsimp only [trIKA, trIKA_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2]; dy_le) (append2_ev_at _ _ _ t4_length)
theorem trIKA_compromise_indices : evIdx trIKA isCompromise = [22] := by
  dsimp only [trIKA]; rw [evIdx_forgedBobStartTr_false _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2]; dy_ev_peel
  dsimp only [compIkTr, advSetup]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp, t4_length]; rfl
theorem trIKA_trExposure_indices : trEvIdx trIKA isAnyTRExposure = [] := by
  dsimp only [trIKA]; rw [trEvIdx_forgedBobStartTr]; change evIdxOf TREvent _ _ = _
  dsimp only [trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]; dy_ev_peel; exact trEvIdx_t4
theorem trIKA_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trIKA advForgedBobKeys k :=
  not_sessionStateExposed_of_no_trExposure trIKA_trExposure_indices _ k
theorem trIKA_knows_block {k : Bytes} (hk : IsHandshakeBlock advForgedBobKeys k) : k.AttackerKnows trIKA := trIKA_core.2 hk

@[expose] def trSPKB_pre : ExecTrace := forgedPreKeyPrefix (compSpkTr advSetup "bob" advSpkB) advIkA advIkB advSpkB advPqskB
@[expose] def trSPKB : ExecTrace := forgedBobStartTr trSPKB_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

private theorem trSPKB_core : trSPKB.Reachable reachability ∧ ∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trSPKB := by
  have h4c : t4 ≤ compSpkTr advSetup "bob" advSpkB := by dsimp only [compSpkTr]; dy_le
  have hle := (forgedPreKey_entries (compSpkTr advSetup "bob" advSpkB) advIkA advIkB advSpkB advPqskB).1
  have hc_tr : compSpkTr advSetup "bob" advSpkB ≤ trSPKB :=
    Trace.le_trans _ _ _ (Trace.le_trans _ _ _ hle (Trace.append_le _ _)) (by dsimp only [trSPKB, forgedBobStartTr]; dy_le)
  exact forgedPreKey_bob_core (compSpkTr_reach (idx := 13) advSetup_reach t4_facts.2.2.2.2.1) h4c
    (ak_agree (ak_net (at?_mono (Trace.le_trans _ _ _ h4c hle) t4_ikA_at)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))
    (ak_agree (ak_net (at?_mono (Trace.le_trans _ _ _ h4c hc_tr) t4_ikA_at)) (ak_net (at?_mono hc_tr (append2_snd_at _ _ _ rfl))))

theorem trSPKB_reach : trSPKB.Reachable reachability := trSPKB_core.1
theorem trSPKB_bobDone :
    trSPKB.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA) (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 :=
  forgedBobStartTr_done_at _ _ _ _ _ _ _ (by dsimp only [trSPKB_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]; simp only [dylean_trace_simps, t4_length])
theorem trSPKB_compSPK : trSPKB.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk advSpkB)) 22 :=
  eventLoggedAt_mono (by dsimp only [trSPKB, trSPKB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2]; dy_le) (append2_ev_at _ _ _ t4_length)
theorem trSPKB_compromise_indices : evIdx trSPKB isCompromise = [22] := by
  dsimp only [trSPKB]; rw [evIdx_forgedBobStartTr_false _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trSPKB_pre, forgedPreKeyPrefix, forgedPreKeyStage2]; dy_ev_peel
  dsimp only [compSpkTr, advSetup]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp, t4_length]; rfl
theorem trSPKB_trExposure_indices : trEvIdx trSPKB isAnyTRExposure = [] := by
  dsimp only [trSPKB]; rw [trEvIdx_forgedBobStartTr]; change evIdxOf TREvent _ _ = _
  dsimp only [trSPKB_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]; dy_ev_peel; exact trEvIdx_t4
theorem trSPKB_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trSPKB advForgedBobKeys k :=
  not_sessionStateExposed_of_no_trExposure trSPKB_trExposure_indices _ k
theorem trSPKB_knows_block {k : Bytes} (hk : IsHandshakeBlock advForgedBobKeys k) : k.AttackerKnows trSPKB := trSPKB_core.2 hk

@[expose] def trBrokenDHB_pre : ExecTrace := forgedPreKeyPrefix (invertTr (breakDHTr advSetup) advIkA) advIkA advIkB advSpkB advPqskB
@[expose] def trBrokenDHB : ExecTrace := forgedBobStartTr trBrokenDHB_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

private theorem trBrokenDHB_core : trBrokenDHB.Reachable reachability ∧ ∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trBrokenDHB := by
  have h4i : t4 ≤ invertTr (breakDHTr advSetup) advIkA := by dsimp only [invertTr, breakDHTr]; dy_le
  have hle := (forgedPreKey_entries (invertTr (breakDHTr advSetup) advIkA) advIkA advIkB advSpkB advPqskB).1
  have hi_tr : invertTr (breakDHTr advSetup) advIkA ≤ trBrokenDHB :=
    Trace.le_trans _ _ _ (Trace.le_trans _ _ _ hle (Trace.append_le _ _)) (by dsimp only [trBrokenDHB, forgedBobStartTr]; dy_le)
  have ri := invertDH_reach_sk (pkIdx := 2) (breakDHTr_reach advSetup_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) t4_ikA_at)
  exact forgedPreKey_bob_core ri h4i
    (ak_agree_direct (ak_net (at?_mono (Trace.le_trans _ _ _ h4i hle) t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))
    (ak_agree_direct (ak_net (at?_mono (Trace.le_trans _ _ _ h4i hi_tr) t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hi_tr (append2_snd_at _ _ _ rfl))))

theorem trBrokenDHB_reach : trBrokenDHB.Reachable reachability := trBrokenDHB_core.1
theorem trBrokenDHB_bobDone :
    trBrokenDHB.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA) (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 :=
  forgedBobStartTr_done_at _ _ _ _ _ _ _ (by dsimp only [trBrokenDHB_pre, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]; simp only [dylean_trace_simps, t4_length])
theorem trBrokenDHB_brokenDH : trBrokenDHB.EventLoggedAt PQXDHEvent.BrokenDH 22 :=
  eventLoggedAt_mono (by dsimp only [trBrokenDHB, trBrokenDHB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr]; dy_le) (append1_ev_at _ _ t4_length)
theorem trBrokenDHB_compromise_indices : evIdx trBrokenDHB isCompromise = [22] := by
  dsimp only [trBrokenDHB]; rw [evIdx_forgedBobStartTr_false _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trBrokenDHB_pre, forgedPreKeyPrefix, forgedPreKeyStage2]; dy_ev_peel
  dsimp only [invertTr, breakDHTr, advSetup]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp, t4_length]; rfl
theorem trBrokenDHB_trExposure_indices : trEvIdx trBrokenDHB isAnyTRExposure = [] := by
  dsimp only [trBrokenDHB]; rw [trEvIdx_forgedBobStartTr]; change evIdxOf TREvent _ _ = _
  dsimp only [trBrokenDHB_pre, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]; dy_ev_peel; exact trEvIdx_t4
theorem trBrokenDHB_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trBrokenDHB advForgedBobKeys k :=
  not_sessionStateExposed_of_no_trExposure trBrokenDHB_trExposure_indices _ k
theorem trBrokenDHB_knows_block {k : Bytes} (hk : IsHandshakeBlock advForgedBobKeys k) : k.AttackerKnows trBrokenDHB := trBrokenDHB_core.2 hk

/-! ### Witness Trace `trAlias` -/

@[expose] def trAlias1 : ExecTrace := compIkTr t4 "bob" ikB
@[expose] def trAlias2 : ExecTrace := regCorruptTr trAlias1 "carol" ikB
@[expose] def trAlias3 : ExecTrace := aliceTr trAlias2 "alice" "carol" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev trAlias_out : AliceHandshakeOut := aliceOut trAlias2 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev trAlias_keys : HandshakeKeys := trAlias_out.keys
abbrev trAlias_dhsA : Bytes := rnd 28 32
@[expose] def trAlias_stA0 : TRState := aliceSt "carol" trAlias_out trAlias_dhsA
abbrev trAlias_m0 : Bytes := rnd 35 32
abbrev trAlias_coins0 : Bytes := rnd 36 32
@[expose] def trAlias_key0 : Bytes := (Spqr.spqrSend trAlias_stA0.spqr trAlias_coins0).2.1
def trAlias_pqm0 : Bytes := (Spqr.spqrSend trAlias_stA0.spqr trAlias_coins0).2.2
@[expose] def trAlias4 : ExecTrace := encTr trAlias3 "alice" 34 trAlias_stA0 trAlias_key0
def trAlias_mh : PreKeyMsgHandles := { ek := 29, ct := 30, msg := 41 }
abbrev trAlias_dhsB1 : Bytes := rnd 42 32
def trAlias_stB00 : TRState := bobSt0 "alice" ikB spkB (dhPk ikA) trAlias_keys (encSig trAlias_stA0 trAlias_coins0 trAlias_key0 trAlias_m0)
@[expose] def trAlias_stB0' : TRState := (ratchetState trAlias_stB00 (dhPk trAlias_dhsA) trAlias_dhsB1).1
def trAlias_cB : RecvChain := (ratchetState trAlias_stB00 (dhPk trAlias_dhsA) trAlias_dhsB1).2
def trAlias_cB' : RecvChain := { trAlias_cB with chainKey := (kdfCk trAlias_cB.chainKey).1, index := 1 }
@[expose] def trAlias_seedB0 : Bytes := (kdfCk trAlias_cB.chainKey).2
@[expose] def trAlias_stB1 : TRState := { trAlias_stB0' with recv := [trAlias_cB'], spqr := recvSt (Spqr.spqrInit trAlias_keys.pqr spqrB2A) trAlias_pqm0 }

@[expose] def trAlias : ExecTrace :=
  let tr1 := (trAlias4.append (RndE 32)).append (NetE trAlias_key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none trAlias_out.ek trAlias_out.ct trAlias_keys))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk trAlias_dhsA) (dhPk trAlias_dhsB1)))).append
      (EvT (.HonestDH (trAlias_stB0'.sessionInfo "bob") trAlias_dhsB1 0))).append
      (EvC (.HandshakeSession (trAlias_stB0'.sessionInfo "bob") 44))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk trAlias_dhsA) 0 trAlias_m0))).append
    (EvT (.MessageKey (trAlias_stB0'.sessionInfo "bob") .receiver trAlias_seedB0 trAlias_key0 0 2 50))).append
    (StT "bob" trAlias_stB1)

theorem trAlias_seedB0_eq : (kdfCk trAlias_stA0.cks).2 = trAlias_seedB0 := by
  show (kdfCk (createChain trAlias_keys.rk (dhPk spkB) trAlias_dhsA).2).2 = (kdfCk (createChain trAlias_keys.rk (dhPk trAlias_dhsA) spkB).2).2
  rw [createChain_comm trAlias_keys.rk trAlias_dhsA spkB]

theorem trAlias_reach : trAlias.Reachable reachability := by
  obtain ⟨ha1, ha4, _, hb9, hs13, hs14, hs15, hp19, hp20, hp21⟩ := t4_facts
  have hl1 : trAlias1.length = 24 := by dsimp only [trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length]
  have hl2 : trAlias2.length = 26 := by dsimp only [trAlias2, regCorruptTr]; simp only [dylean_trace_simps, hl1]
  have hl3 : trAlias3.length = 35 := by dsimp only [trAlias3, aliceTr]; simp only [dylean_trace_simps, hl2]
  have hl4 : trAlias4.length = 42 := by dsimp only [trAlias4]; simp only [dylean_trace_simps, hl3]
  have r1 := compIkTr_reach (idx := 9) t4_reach hb9
  have hunreg : (!PQXDH.isRegisteredB trAlias1 "carol") = true := by
    unfold PQXDH.isRegisteredB; rw [someEventB_of_evIdxOf_nil]; rfl
    dsimp only [trAlias1, compIkTr]; dy_ev_peel
    rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
    rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
    rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
    rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; exact evIdxOf_nil _ _
  have r2 := regCorruptTr_reach (skIdx := 23) r1 hunreg (append2_snd_at _ _ _ (by rw [t4_length]))
  have h4_2 : t4 ≤ trAlias2 := by dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_le
  have r3 : trAlias3.Reachable reachability := reach_of_runs
    (Runs.aliceStart (idH := 4) (regB := 24) (h := bh1) (honest := false)
      (at?_mono h4_2 ha4) (by dsimp only [trAlias2, regCorruptTr]; dy_at [hl1])
      (at?_mono h4_2 hs14) (at?_mono h4_2 hs15) (at?_mono h4_2 hp20) (at?_mono h4_2 hp21)
      (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk spkB)) (aliceStart_reachable r2)
  have af := aliceTrOpt_facts trAlias2 "alice" "carol" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none
  have hst34 : trAlias3.at? 34 = some (StT "alice" trAlias_stA0) := by
    have h := af.2.2.2; rw [hl2] at h; exact h
  have r4 : trAlias4.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := trAlias3) (stH := 34) (pqH := 37) (st := trAlias_stA0) (pq := trAlias_key0)
      hst34 (by decide) (encTr_pq_pre trAlias3 trAlias_stA0 trAlias_key0 (by rw [hl3]; rfl) (by rw [hl3])))
    (messageEncrypt_reachable r3 (hcur := by dsimp only [trAlias3, aliceTr, aliceTrOpt]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, hl2])))
  have h3_4 : trAlias3 ≤ trAlias4 := encTr_le _ _ _ _ _
  have h4_4 : t4 ≤ trAlias4 := Trace.le_trans _ _ _ (Trace.le_trans _ _ _ h4_2 (aliceTrOpt_le _ _ _ _ _ _ _ _)) h3_4
  have hset : setRecvChain trAlias_stB0'.recv trAlias_cB' = [trAlias_cB'] := by
    simp [setRecvChain, trAlias_stB0', ratchetState, trAlias_cB', trAlias_cB, trAlias_stB00, bobSt0, maxReceiverChains]
  exact reach_of_runs (runs_cast (Runs.bobStart (kh := kh1) (mh := trAlias_mh) (keys := trAlias_keys)
    (msg := encSig trAlias_stA0 trAlias_coins0 trAlias_key0 trAlias_m0) (t := encMsg trAlias_stA0 trAlias_coins0 trAlias_key0 trAlias_m0)
    (st' := trAlias_stB0') (c := trAlias_cB) (c' := trAlias_cB') (seed := trAlias_seedB0) (pq := trAlias_key0) (m := trAlias_m0)
    (at?_mono h4_4 hb9) (at?_mono h4_4 hs13) (at?_mono h4_4 hp19) rfl (at?_mono h4_4 ha1)
    (at?_mono h3_4 (at?_idx_eq af.1 (by dsimp only [trAlias_mh]; rw [hl2])))
    (at?_mono h3_4 (at?_idx_eq af.2.1 (by dsimp only [trAlias_mh]; rw [hl2])))
    (isCanonicalKey_dhPk _) (bobAgreement_honest ikA (rnd trAlias2.length 32) ikB spkB pqskB (rnd (trAlias2.length + 1) 32))
    (encTr_msg_at trAlias3 "alice" 34 trAlias_stA0 trAlias_coins0 trAlias_key0 trAlias_m0 (by rw [hl3]) (by rw [hl3]) (by rw [hl3]; rfl))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk trAlias_dhsA) (by rw [hl4]; rfl) rfl
    (spqrRecv_init_agree trAlias_keys.pqr trAlias_coins0 trAlias_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _))
    (at?_mono (by dy_le) (encTr_pq_at trAlias3 "alice" 34 trAlias_stA0 trAlias_key0 trAlias_key0 (by rw [hl3]; rfl) (by rw [hl3])))
    (mac_ok trAlias_seedB0_eq rfl rfl) (dec_ok trAlias_seedB0_eq) (stOut := trAlias_stB1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [trAlias]; simp only [dylean_trace_simps, hl4]; rfl)) (bobStart_reachable r4)

private theorem trAlias3_le_trAlias : trAlias3 ≤ trAlias := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dsimp only [trAlias]; dy_le)
private theorem trAlias2_le_trAlias : trAlias2 ≤ trAlias := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) trAlias3_le_trAlias

theorem trAlias_aliceDone :
    trAlias.EventLoggedAt (PQXDHEvent.AliceDone "alice" "carol" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none trAlias_out.ek trAlias_out.ct trAlias_keys) 31 :=
  eventLoggedAt_mono trAlias3_le_trAlias
    (eventLoggedAt_idx_eq (aliceTrOpt_facts trAlias2 "alice" "carol" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none).2.2.1
      (by dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length]))
abbrev trAlias_aliceDone_carol := trAlias_aliceDone
theorem trAlias_bobDone :
    trAlias.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none trAlias_out.ek trAlias_out.ct trAlias_keys) 44 :=
  eventLoggedAt_of_at? (by
    have hl4 : trAlias4.length = 42 := by dsimp only [trAlias4, trAlias3, aliceTr, trAlias2, regCorruptTr, trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length]
    dsimp only [trAlias]; dy_at [hl4])
theorem trAlias_compIK : trAlias.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 22 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ (by dsimp only [trAlias2, regCorruptTr]; dy_le) trAlias2_le_trAlias) (append2_ev_at _ _ _ t4_length)
theorem trAlias_regCarol : trAlias.EventLoggedAt (PQXDHEvent.IdentityRegistered "carol" (dhPk ikB) (Signature.vk ikB) false) 24 :=
  eventLoggedAt_mono trAlias2_le_trAlias (append2_ev_at _ _ _ (by dsimp only [trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length]))
abbrev isAliceDoneBob : PQXDHEvent → Bool := fun | .AliceDone "alice" "bob" .. => true | _ => false
theorem trAlias_aliceDoneBob_indices : evIdx trAlias isAliceDoneBob = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trAlias]; dy_ev_peel
  dsimp only [trAlias4]; rw [evIdxOf_encTr_pq]
  dsimp only [trAlias3, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
theorem trAlias_no_aliceDone_bob (ikA' ikB' spk' pqpk' : Bytes) (opk' : Option Bytes) (ek' ct' : Bytes) (keys' : HandshakeKeys) :
    ¬ trAlias.EventLogged (PQXDHEvent.AliceDone "alice" "bob" ikA' ikB' spk' pqpk' opk' ek' ct' keys') :=
  not_logged trAlias_aliceDoneBob_indices rfl
theorem trAlias_compIK_carol : trAlias.EventLoggedAt (PQXDHEvent.CompromisedIK "carol" (dhPk ikB)) 25 :=
  eventLoggedAt_mono trAlias2_le_trAlias (eventLoggedAt_of_at? (append2_snd_at _ _ _ (by dsimp only [trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length])))
theorem trAlias_compromise_indices : evIdx trAlias isCompromise = [22, 25] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trAlias]; dy_ev_peel
  dsimp only [trAlias4]; rw [evIdxOf_encTr_pq]
  dsimp only [trAlias3, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [trAlias2, regCorruptTr]; rw [evIdxOf_append_ev, show isCompromise (.CompromisedIK "carol" (dhPk ikB)) = true from rfl]
  dy_ev_peel; dsimp only [trAlias1, compIkTr]
  rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, evIdxOf_t4_comp]; simp only [dylean_trace_simps, t4_length]; rfl
theorem trAlias_trExposure_indices : trEvIdx trAlias isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trAlias]; dy_ev_peel
  dsimp only [trAlias4]; rw [show evIdxOf TREvent (encTr _ _ _ _ _) _ = trEvIdx trAlias3 isAnyTRExposure from trEvIdx_encTr _ _ _ _ _]
  dsimp only [trAlias3, aliceTr]; rw [trEvIdx_aliceTrOpt]; change evIdxOf TREvent _ _ = _
  dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_ev_peel; exact trEvIdx_t4

/-! ## Post-Exchange Compromise Witness Traces on Honest Sessions -/

/-! ### `trThm7Case1_pq` and `trThm7Case1_kem` -/

@[expose] def trThm7Case1_pq : ExecTrace := compPqTr (compSpkTr (compIkTr t5 "bob" ikB) "bob" spkB) "bob" pqskB
theorem trThm7Case1_pq_reach : trThm7Case1_pq.Reachable reachability := respComp_pq_core t5_reach t4_le_t5
theorem trThm7Case1_pq_aliceDone : trThm7Case1_pq.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_pq, compPqTr, compSpkTr, compIkTr]; dy_le) t5_aliceDone_at
theorem trThm7Case1_pq_compIK : trThm7Case1_pq.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 31 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_pq, compPqTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ t5_length)
theorem trThm7Case1_pq_compSPK : trThm7Case1_pq.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 33 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_pq, compPqTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, t5_length]))
theorem trThm7Case1_pq_compPQ : trThm7Case1_pq.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 35 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, t5_length])
theorem trThm7Case1_pq_compromise_indices : evIdx trThm7Case1_pq isCompromise = [31, 33, 35] := by
  dsimp only [trThm7Case1_pq, compPqTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t5_comp]; simp only [dylean_trace_simps, t5_length]; rfl
theorem trThm7Case1_pq_trExposure_indices : trEvIdx trThm7Case1_pq isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm7Case1_pq, compPqTr, compSpkTr, compIkTr]; dy_ev_peel; exact trEvIdx_t5
theorem trThm7Case1_pq_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm7Case1_pq keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm7Case1_pq_trExposure_indices _ k
theorem trThm7Case1_pq_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm7Case1_pq :=
  have h5 : t5 ≤ trThm7Case1_pq := by dsimp only [trThm7Case1_pq, compPqTr, compSpkTr, compIkTr]; dy_le
  respComp_knows (opkSk := none) (Trace.le_trans _ _ _ t4_le_t5 h5) (ak_net (at?_mono h5 t5_ek_at)) (ak_net (at?_mono h5 t5_ct_at)) trivial (.inl rfl) hk

def trThm7Case1_kem : ExecTrace := invertTr (breakKEMTr (compSpkTr (compIkTr t5 "bob" ikB) "bob" spkB)) pqskB
theorem trThm7Case1_kem_reach : trThm7Case1_kem.Reachable reachability := respComp_kem_core t5_reach t4_le_t5
theorem trThm7Case1_kem_aliceDone : trThm7Case1_kem.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_kem, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le) t5_aliceDone_at
theorem trThm7Case1_kem_compIK : trThm7Case1_kem.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 31 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_kem, invertTr, breakKEMTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ t5_length)
theorem trThm7Case1_kem_compSPK : trThm7Case1_kem.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 33 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case1_kem, invertTr, breakKEMTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, t5_length]))
theorem trThm7Case1_kem_brokenKEM : trThm7Case1_kem.EventLoggedAt PQXDHEvent.BrokenKEM 35 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, t5_length])
theorem trThm7Case1_kem_compromise_indices : evIdx trThm7Case1_kem isCompromise = [31, 33, 35] := by
  dsimp only [trThm7Case1_kem, invertTr, breakKEMTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t5_comp]; simp only [dylean_trace_simps, t5_length]; rfl
theorem trThm7Case1_kem_trExposure_indices : trEvIdx trThm7Case1_kem isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm7Case1_kem, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_ev_peel; exact trEvIdx_t5
theorem trThm7Case1_kem_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm7Case1_kem keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm7Case1_kem_trExposure_indices _ k
theorem trThm7Case1_kem_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm7Case1_kem :=
  have h5 : t5 ≤ trThm7Case1_kem := by dsimp only [trThm7Case1_kem, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le
  respComp_knows (opkSk := none) (Trace.le_trans _ _ _ t4_le_t5 h5) (ak_net (at?_mono h5 t5_ek_at)) (ak_net (at?_mono h5 t5_ct_at)) trivial (.inr rfl) hk

/-! ### `trThm7Case3_pq` and `trThm7Case3_kem` -/

private theorem t5_breakDH_reach : (invertTr (invertTr (breakDHTr t5) ikB) spkB).Reachable reachability :=
  invertDH_reach_sk (pkIdx := 14)
    (invertDH_reach_sk (pkIdx := 7) (breakDHTr_reach t5_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (le_append_of_le t4_le_t5 _) t4_ikB_at))
    (someEventB_of_at? (at?_mono (Trace.append_le _ _) (Trace.at?_append _ _)) rfl) (at?_mono (le_append2 t4_le_t5 _ _) t4_facts.2.2.2.2.2.1)

@[expose] def trThm7Case3_pq : ExecTrace := compPqTr (invertTr (invertTr (breakDHTr t5) ikB) spkB) "bob" pqskB
theorem trThm7Case3_pq_reach : trThm7Case3_pq.Reachable reachability :=
  compPqTr_reach (idx := 19) t5_breakDH_reach (at?_mono (le_append_of_le (le_append2 t4_le_t5 _ _) _) t4_facts.2.2.2.2.2.2.2.1)
theorem trThm7Case3_pq_aliceDone : trThm7Case3_pq.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case3_pq, compPqTr, invertTr, breakDHTr]; dy_le) t5_aliceDone_at
theorem trThm7Case3_pq_brokenDH : trThm7Case3_pq.EventLoggedAt PQXDHEvent.BrokenDH 31 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case3_pq, compPqTr, invertTr]; dy_le) (append1_ev_at _ _ t5_length)
theorem trThm7Case3_pq_compPQ : trThm7Case3_pq.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 34 :=
  append2_ev_at _ _ _ (by dsimp only [invertTr, breakDHTr]; simp only [dylean_trace_simps, t5_length])
theorem trThm7Case3_pq_compromise_indices : evIdx trThm7Case3_pq isCompromise = [31, 34] := by
  dsimp only [trThm7Case3_pq, compPqTr, invertTr, breakDHTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_net, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t5_comp]; simp only [dylean_trace_simps, t5_length]; rfl
theorem trThm7Case3_pq_trExposure_indices : trEvIdx trThm7Case3_pq isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm7Case3_pq, compPqTr, invertTr, breakDHTr]; dy_ev_peel; exact trEvIdx_t5
theorem trThm7Case3_pq_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm7Case3_pq keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm7Case3_pq_trExposure_indices _ k
theorem trThm7Case3_pq_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm7Case3_pq :=
  have h5 : t5 ≤ trThm7Case3_pq := by dsimp only [trThm7Case3_pq, compPqTr, invertTr, breakDHTr]; dy_le
  ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
    (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_t5 h5) t4_ikA_at)) (ak_net (at?_mono h5 t5_ek_at))
    (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl))) (ak_net (at?_mono (by dy_le) (at?_append_at _ _ rfl)))
    (ak_net (append2_snd_at _ _ _ rfl)) trivial (ak_net (at?_mono h5 t5_ct_at)) hk

@[expose] def trThm7Case3_kem : ExecTrace := invertTr (breakKEMTr (invertTr (invertTr (breakDHTr t5) ikB) spkB)) pqskB
theorem trThm7Case3_kem_reach : trThm7Case3_kem.Reachable reachability :=
  invertKEM_reach_sk (pkIdx := 20) (breakKEMTr_reach t5_breakDH_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl)
    (at?_mono (le_append2 (le_append2 t4_le_t5 _ _) _ _) t4_facts.2.2.2.2.2.2.2.2.1)
theorem trThm7Case3_kem_aliceDone : trThm7Case3_kem.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case3_kem, invertTr, breakKEMTr, breakDHTr]; dy_le) t5_aliceDone_at
theorem trThm7Case3_kem_brokenDH : trThm7Case3_kem.EventLoggedAt PQXDHEvent.BrokenDH 31 :=
  eventLoggedAt_mono (by dsimp only [trThm7Case3_kem, invertTr, breakKEMTr]; dy_le) (append1_ev_at _ _ t5_length)
theorem trThm7Case3_kem_brokenKEM : trThm7Case3_kem.EventLoggedAt PQXDHEvent.BrokenKEM 34 :=
  append2_ev_at _ _ _ (by dsimp only [invertTr, breakDHTr]; simp only [dylean_trace_simps, t5_length])
theorem trThm7Case3_kem_compromise_indices : evIdx trThm7Case3_kem isCompromise = [31, 34] := by
  dsimp only [trThm7Case3_kem, invertTr, breakKEMTr, breakDHTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_net, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t5_comp]; simp only [dylean_trace_simps, t5_length]; rfl
theorem trThm7Case3_kem_trExposure_indices : trEvIdx trThm7Case3_kem isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm7Case3_kem, invertTr, breakKEMTr, breakDHTr]; dy_ev_peel; exact trEvIdx_t5
theorem trThm7Case3_kem_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm7Case3_kem keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm7Case3_kem_trExposure_indices _ k
theorem trThm7Case3_kem_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm7Case3_kem :=
  have h5 : t5 ≤ trThm7Case3_kem := by dsimp only [trThm7Case3_kem, invertTr, breakKEMTr, breakDHTr]; dy_le
  ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
    (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_t5 h5) t4_ikA_at)) (ak_net (at?_mono h5 t5_ek_at))
    (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl))) (ak_net (at?_mono (by dy_le) (at?_append_at _ _ rfl)))
    (ak_net (append2_snd_at _ _ _ rfl)) trivial (ak_net (at?_mono h5 t5_ct_at)) hk

/-! ### `trThm9Case2`, `trThm9Case3`, `trThm9Case5`, `trThm9Case6` -/

private theorem t4_le_t8 : t4 ≤ t8 := Trace.le_trans _ _ _ t4_le_t5 wTr_le_facts.1

@[expose] def trThm9Case2 : ExecTrace := compPqTr (compSpkTr (compIkTr t8 "bob" ikB) "bob" spkB) "bob" pqskB
theorem trThm9Case2_reach : trThm9Case2.Reachable reachability := respComp_pq_core t8_reach t4_le_t8
theorem trThm9Case2_bobDone : trThm9Case2.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2, compPqTr, compSpkTr, compIkTr]; dy_le) t8_bobDone_at
theorem trThm9Case2_compIK : trThm9Case2.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2, compPqTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ t8_length)
theorem trThm9Case2_compSPK : trThm9Case2.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 56 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2, compPqTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, t8_length]))
theorem trThm9Case2_compPQ : trThm9Case2.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 58 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, t8_length])
theorem trThm9Case2_compromise_indices : evIdx trThm9Case2 isCompromise = [54, 56, 58] := by
  dsimp only [trThm9Case2, compPqTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t8_comp]; simp only [dylean_trace_simps, t8_length]; rfl
theorem trThm9Case2_trExposure_indices : trEvIdx trThm9Case2 isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case2, compPqTr, compSpkTr, compIkTr]; dy_ev_peel; exact trEvIdx_t8
theorem trThm9Case2_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case2 keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case2_trExposure_indices _ k
theorem trThm9Case2_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm9Case2 :=
  have h5 : t5 ≤ trThm9Case2 := Trace.le_trans _ _ _ wTr_le_facts.1 (by dsimp only [trThm9Case2, compPqTr, compSpkTr, compIkTr]; dy_le)
  respComp_knows (opkSk := none) (Trace.le_trans _ _ _ t4_le_t5 h5) (ak_net (at?_mono h5 t5_ek_at)) (ak_net (at?_mono h5 t5_ct_at)) trivial (.inl rfl) hk

def trThm9Case3 : ExecTrace := invertTr (breakKEMTr (compSpkTr (compIkTr t8 "bob" ikB) "bob" spkB)) pqskB
theorem trThm9Case3_reach : trThm9Case3.Reachable reachability := respComp_kem_core t8_reach t4_le_t8
theorem trThm9Case3_bobDone : trThm9Case3.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le) t8_bobDone_at
theorem trThm9Case3_compIK : trThm9Case3.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3, invertTr, breakKEMTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ t8_length)
theorem trThm9Case3_compSPK : trThm9Case3.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 56 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3, invertTr, breakKEMTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, t8_length]))
theorem trThm9Case3_brokenKEM : trThm9Case3.EventLoggedAt PQXDHEvent.BrokenKEM 58 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, t8_length])
theorem trThm9Case3_compromise_indices : evIdx trThm9Case3 isCompromise = [54, 56, 58] := by
  dsimp only [trThm9Case3, invertTr, breakKEMTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t8_comp]; simp only [dylean_trace_simps, t8_length]; rfl
theorem trThm9Case3_trExposure_indices : trEvIdx trThm9Case3 isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case3, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_ev_peel; exact trEvIdx_t8
theorem trThm9Case3_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case3 keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case3_trExposure_indices _ k
theorem trThm9Case3_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm9Case3 :=
  have h5 : t5 ≤ trThm9Case3 := Trace.le_trans _ _ _ wTr_le_facts.1 (by dsimp only [trThm9Case3, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le)
  respComp_knows (opkSk := none) (Trace.le_trans _ _ _ t4_le_t5 h5) (ak_net (at?_mono h5 t5_ek_at)) (ak_net (at?_mono h5 t5_ct_at)) trivial (.inr rfl) hk

private theorem t8_breakDH_reach : (invertTr (invertTr (breakDHTr t8) ikA) (rnd 22 32)).Reachable reachability :=
  invertDH_reach_sk (pkIdx := 25)
    (invertDH_reach_sk (pkIdx := 2) (breakDHTr_reach t8_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (le_append_of_le t4_le_t8 _) t4_ikA_at))
    (someEventB_of_at? (at?_mono (Trace.append_le _ _) (Trace.at?_append _ _)) rfl)
    (at?_mono (le_append2 wTr_le_facts.1 _ _) (by simpa only [t4_length] using t5_ek_at))

def trThm9Case5 : ExecTrace := compPqTr (invertTr (invertTr (breakDHTr t8) ikA) (rnd 22 32)) "bob" pqskB
theorem trThm9Case5_reach : trThm9Case5.Reachable reachability :=
  compPqTr_reach (idx := 19) t8_breakDH_reach (at?_mono (le_append_of_le (le_append2 t4_le_t8 _ _) _) t4_facts.2.2.2.2.2.2.2.1)
theorem trThm9Case5_bobDone : trThm9Case5.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case5, compPqTr, invertTr, breakDHTr]; dy_le) t8_bobDone_at
theorem trThm9Case5_brokenDH : trThm9Case5.EventLoggedAt PQXDHEvent.BrokenDH 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case5, compPqTr, invertTr]; dy_le) (append1_ev_at _ _ t8_length)
theorem trThm9Case5_compPQ : trThm9Case5.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 57 :=
  append2_ev_at _ _ _ (by dsimp only [invertTr, breakDHTr]; simp only [dylean_trace_simps, t8_length])
theorem trThm9Case5_compromise_indices : evIdx trThm9Case5 isCompromise = [54, 57] := by
  dsimp only [trThm9Case5, compPqTr, invertTr, breakDHTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_net, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t8_comp]; simp only [dylean_trace_simps, t8_length]; rfl
theorem trThm9Case5_trExposure_indices : trEvIdx trThm9Case5 isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case5, compPqTr, invertTr, breakDHTr]; dy_ev_peel; exact trEvIdx_t8
theorem trThm9Case5_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case5 keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case5_trExposure_indices _ k
theorem trThm9Case5_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm9Case5 :=
  have h5 : t5 ≤ trThm9Case5 := Trace.le_trans _ _ _ wTr_le_facts.1 (by dsimp only [trThm9Case5, compPqTr, invertTr, breakDHTr]; dy_le)
  have h4 := Trace.le_trans _ _ _ t4_le_t5 h5
  ak_aliceAgreement_block_of_initiatorSecrets (opkSk := none)
    (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl)))
    (by rw [t4_length]; exact ak_net (at?_mono (by dy_le) (at?_append_at _ _ rfl)))
    (ak_net (at?_mono h4 t4_ikB_at)) (ak_net (at?_mono h4 t4_facts.2.2.2.2.2.1))
    (ak_net (append2_snd_at _ _ _ rfl)) trivial (ak_net (at?_mono h5 t5_ct_at)) hk

def trThm9Case6 : ExecTrace := invertTr (breakKEMTr (invertTr (invertTr (breakDHTr t8) ikA) (rnd 22 32))) pqskB
theorem trThm9Case6_reach : trThm9Case6.Reachable reachability :=
  invertKEM_reach_sk (pkIdx := 20) (breakKEMTr_reach t8_breakDH_reach) (someEventB_of_at? (Trace.at?_append _ _) rfl)
    (at?_mono (le_append2 (le_append2 t4_le_t8 _ _) _ _) t4_facts.2.2.2.2.2.2.2.2.1)
theorem trThm9Case6_bobDone : trThm9Case6.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case6, invertTr, breakKEMTr, breakDHTr]; dy_le) t8_bobDone_at
theorem trThm9Case6_brokenDH : trThm9Case6.EventLoggedAt PQXDHEvent.BrokenDH 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case6, invertTr, breakKEMTr]; dy_le) (append1_ev_at _ _ t8_length)
theorem trThm9Case6_brokenKEM : trThm9Case6.EventLoggedAt PQXDHEvent.BrokenKEM 57 :=
  append2_ev_at _ _ _ (by dsimp only [invertTr, breakDHTr]; simp only [dylean_trace_simps, t8_length])
theorem trThm9Case6_compromise_indices : evIdx trThm9Case6 isCompromise = [54, 57] := by
  dsimp only [trThm9Case6, invertTr, breakKEMTr, breakDHTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_net, evIdx_append_ev_net _ _ _ _ rfl, evIdx_t8_comp]; simp only [dylean_trace_simps, t8_length]; rfl
theorem trThm9Case6_trExposure_indices : trEvIdx trThm9Case6 isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case6, invertTr, breakKEMTr, breakDHTr]; dy_ev_peel; exact trEvIdx_t8
theorem trThm9Case6_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case6 keys1 k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case6_trExposure_indices _ k
theorem trThm9Case6_knows_block {k : Bytes} (hk : IsHandshakeBlock keys1 k) : k.AttackerKnows trThm9Case6 :=
  have h5 : t5 ≤ trThm9Case6 := Trace.le_trans _ _ _ wTr_le_facts.1 (by dsimp only [trThm9Case6, invertTr, breakKEMTr, breakDHTr]; dy_le)
  have h4 := Trace.le_trans _ _ _ t4_le_t5 h5
  ak_aliceAgreement_block_of_initiatorSecrets (opkSk := none)
    (ak_net (at?_mono (by dy_le) (append2_snd_at _ _ _ rfl)))
    (by rw [t4_length]; exact ak_net (at?_mono (by dy_le) (at?_append_at _ _ rfl)))
    (ak_net (at?_mono h4 t4_ikB_at)) (ak_net (at?_mono h4 t4_facts.2.2.2.2.2.1))
    (ak_net (append2_snd_at _ _ _ rfl)) trivial (ak_net (at?_mono h5 t5_ct_at)) hk

/-! ### Witness Traces `trThm9Case2_opk` and `trThm9Case3_opk` -/

@[expose] def t6Opk_comp : ExecTrace := compOpkTr t6Opk "bob" opkB
abbrev dhsB1Opk_comp : Bytes := rnd 44 32
@[expose] def stB0'Opk_comp : TRState := (ratchetState stB00Opk (dhPk dhsAOpk) dhsB1Opk_comp).1
@[expose] def stB1Opk_comp : TRState := { stB0'Opk_comp with recv := [cB'Opk], spqr := recvSt (Spqr.spqrInit keysOpk.pqr spqrB2A) pqm0Opk }

@[expose] def wTrOpk_comp : ExecTrace :=
  let tr1 := ((t6Opk_comp.append (RndE 32)).append (NetE key0Opk)).append (EvP (.OPKUsed "bob" (dhPk opkB)))
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsAOpk) (dhPk dhsB1Opk_comp)))).append
      (EvT (.HonestDH (stB0'Opk_comp.sessionInfo "bob") dhsB1Opk_comp 0))).append
      (EvC (.HandshakeSession (stB0'Opk_comp.sessionInfo "bob") 47))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsAOpk) 0 m0Opk))).append
    (EvT (.MessageKey (stB0'Opk_comp.sessionInfo "bob") .receiver seedB0Opk key0Opk 0 2 53))).append (StT "bob" stB1Opk_comp)

private theorem t6Opk_comp_length : t6Opk_comp.length = 44 := by dsimp only [t6Opk_comp, compOpkTr]; simp only [dylean_trace_simps, t6Opk_length]
private theorem wTrOpk_comp_length : wTrOpk_comp.length = 54 := by dsimp only [wTrOpk_comp]; simp only [dylean_trace_simps, t6Opk_comp_length]
private theorem t6Opk_comp_le_wTrOpk_comp : t6Opk_comp ≤ wTrOpk_comp := by dsimp only [wTrOpk_comp]; dy_le
private theorem t6Opk_le_wTrOpk_comp : t6Opk ≤ wTrOpk_comp := Trace.le_trans _ _ _ (by dsimp only [t6Opk_comp, compOpkTr]; dy_le) t6Opk_comp_le_wTrOpk_comp
private theorem t4Opk_le_t6Opk : t4Opk ≤ t6Opk := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) (encTr_le _ _ _ _ _)
private theorem t4_le_t6Opk : t4 ≤ t6Opk := Trace.le_trans _ _ _ (by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le) t4Opk_le_t6Opk
private theorem t4_le_wTrOpk_comp : t4 ≤ wTrOpk_comp := Trace.le_trans _ _ _ t4_le_t6Opk t6Opk_le_wTrOpk_comp
private theorem t6Opk_ek_at : t6Opk.at? 29 = some (NetE oOpk.ek) :=
  at?_mono (encTr_le _ _ _ _ _) (at?_idx_eq (aliceTrOpt_facts t4Opk "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB))).1 (by rw [t4Opk_length]))
private theorem t6Opk_ct_at : t6Opk.at? 30 = some (NetE oOpk.ct) :=
  at?_mono (encTr_le _ _ _ _ _) (at?_idx_eq (aliceTrOpt_facts t4Opk "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB))).2.1 (by rw [t4Opk_length]))

private theorem wTrOpk_comp_reach : wTrOpk_comp.Reachable reachability := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have hnoOpk : ∀ p : PQXDHEvent → Bool, (∀ u k v b, p (.IdentityRegistered u k v b) = false) → (∀ u k, p (.SignedPrekeyPublished u k) = false) → (∀ u k, p (.PQPrekeyPublished u k) = false) → (∀ u k, p (.OneTimePrekeyPublished u k) = false) → (∀ a b c d e f g h i j, p (.AliceDone a b c d e f g h i j) = false) → evIdx t6Opk p = [] := by
    intro p h1 h2 h3 h4 h5; change evIdxOf PQXDHEvent _ _ = _; dsimp only [t6Opk]; rw [evIdxOf_encTr_pq]
    dsimp only [t5Opk, aliceTrOpk]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => h5 _ _ _ _ _ _ _ _ _ _)]
    dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h4 _ _)]; dy_ev_peel; exact evIdx_t4_false p h1 h2 h3
  have r6c := compOpkTr_reach (idx := 24) t6Opk_reach
    (at?_mono t4Opk_le_t6Opk (by dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length]))
    (by unfold PQXDH.opkUsedB; rw [someEventB_of_evIdxOf_nil (hnoOpk _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl))]; rfl)
  have h6_6c : t6Opk ≤ t6Opk_comp := by dsimp only [t6Opk_comp, compOpkTr]; dy_le
  have h4_6c : t4 ≤ t6Opk_comp := Trace.le_trans _ _ _ t4_le_t6Opk h6_6c
  have hset : setRecvChain stB0'Opk_comp.recv cB'Opk = [cB'Opk] := by
    simp [setRecvChain, stB0'Opk_comp, ratchetState, cB'Opk, cBOpk, stB00Opk, bobSt0, maxReceiverChains]
  exact reach_of_runs (runs_cast (Runs.bobStartOpk (kh := khOpk) (mh := mhOpk) (keys := keysOpk)
    (msg := encSig stA0Opk coins0Opk key0Opk m0Opk) (t := encMsg stA0Opk coins0Opk key0Opk m0Opk)
    (st' := stB0'Opk_comp) (c := cBOpk) (c' := cB'Opk) (seed := seedB0Opk) (pq := key0Opk) (m := m0Opk)
    (at?_mono h4_6c hb9) (at?_mono h4_6c hs13) (at?_mono h4_6c hp19) rfl
    (at?_mono h6_6c (at?_mono t4Opk_le_t6Opk (by dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length])))
    (at?_mono h4_6c ha1) (at?_mono h6_6c t6Opk_ek_at) (at?_mono h6_6c t6Opk_ct_at) (isCanonicalKey_dhPk _)
    (bobAgreement_honest_opk ikA (rnd t4Opk.length 32) ikB spkB pqskB opkB (rnd (t4Opk.length + 1) 32))
    (at?_mono h6_6c (encTr_msg_at t5Opk "alice" 34 stA0Opk coins0Opk key0Opk m0Opk (by rw [t5Opk_length]) (by rw [t5Opk_length]) (by rw [t5Opk_length]; rfl)))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsAOpk) (by rw [t6Opk_comp_length]; rfl) rfl
    (show Spqr.spqrRecv stB0'Opk_comp.spqr pqm0Opk 1 = _ from recv7Opk)
    (at?_mono (le_append2 h6_6c _ _) (encTr_pq_at t5Opk "alice" 34 stA0Opk key0Opk key0Opk (by rw [t5Opk_length]; rfl) (by rw [t5Opk_length])))
    (mac_ok seedB0Opk_eq rfl rfl) (dec_ok seedB0Opk_eq)
    (by unfold PQXDH.opkUsedB; rw [someEventB_of_evIdxOf_nil]; rfl; dsimp only [t6Opk_comp, compOpkTr]; dy_ev_peel; exact hnoOpk _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl))
    (stOut := stB1Opk_comp) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [wTrOpk_comp]; simp only [dylean_trace_simps, t6Opk_comp_length]; rfl)) (bobStart_reachable r6c)

private theorem wTrOpk_comp_bobDone_at : wTrOpk_comp.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 47 :=
  eventLoggedAt_of_at? (by dsimp only [wTrOpk_comp]; dy_at [t6Opk_comp_length])
private theorem wTrOpk_comp_compOPK_at : wTrOpk_comp.EventLoggedAt (PQXDHEvent.CompromisedOPK "bob" (dhPk opkB)) 42 :=
  eventLoggedAt_mono t6Opk_comp_le_wTrOpk_comp (append2_ev_at _ _ _ t6Opk_length)
private theorem wTrOpk_comp_netOpk_at : wTrOpk_comp.at? 43 = some (NetE opkB) :=
  at?_mono t6Opk_comp_le_wTrOpk_comp (append2_snd_at _ _ _ (by rw [t6Opk_length]))
private theorem wTrOpk_comp_compromise_indices : evIdx wTrOpk_comp isCompromise = [42] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [wTrOpk_comp]; dy_ev_peel
  dsimp only [t6Opk_comp, compOpkTr]; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, show isCompromise _ = true from rfl, t6Opk_length]
  dsimp only [t6Opk]; rw [evIdxOf_encTr_pq]; dsimp only [t5Opk, aliceTrOpk]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel; rw [evIdxOf_t4_comp]; rfl
private theorem wTrOpk_comp_trExposure_indices : trEvIdx wTrOpk_comp isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [wTrOpk_comp, t6Opk_comp, compOpkTr]; dy_ev_peel
  dsimp only [t6Opk]; rw [show evIdxOf TREvent (encTr _ _ _ _ _) _ = trEvIdx t5Opk isAnyTRExposure from trEvIdx_encTr _ _ _ _ _]
  dsimp only [t5Opk, aliceTrOpk]; rw [trEvIdx_aliceTrOpt]; change evIdxOf TREvent _ _ = _
  dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel; exact trEvIdx_t4

def trThm9Case2_opk : ExecTrace := compPqTr (compSpkTr (compIkTr wTrOpk_comp "bob" ikB) "bob" spkB) "bob" pqskB
theorem trThm9Case2_opk_reach : trThm9Case2_opk.Reachable reachability := respComp_pq_core wTrOpk_comp_reach t4_le_wTrOpk_comp
theorem trThm9Case2_opk_bobDone : trThm9Case2_opk.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2_opk, compPqTr, compSpkTr, compIkTr]; dy_le) wTrOpk_comp_bobDone_at
theorem trThm9Case2_opk_compIK : trThm9Case2_opk.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2_opk, compPqTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ wTrOpk_comp_length)
theorem trThm9Case2_opk_compSPK : trThm9Case2_opk.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 56 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2_opk, compPqTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, wTrOpk_comp_length]))
theorem trThm9Case2_opk_compPQ : trThm9Case2_opk.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 58 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, wTrOpk_comp_length])
theorem trThm9Case2_opk_compOPK : trThm9Case2_opk.EventLoggedAt (PQXDHEvent.CompromisedOPK "bob" (dhPk opkB)) 42 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case2_opk, compPqTr, compSpkTr, compIkTr]; dy_le) wTrOpk_comp_compOPK_at
theorem trThm9Case2_opk_compromise_indices : evIdx trThm9Case2_opk isCompromise = [42, 54, 56, 58] := by
  dsimp only [trThm9Case2_opk, compPqTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, wTrOpk_comp_compromise_indices]; simp only [dylean_trace_simps, wTrOpk_comp_length]; rfl
theorem trThm9Case2_opk_trExposure_indices : trEvIdx trThm9Case2_opk isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case2_opk, compPqTr, compSpkTr, compIkTr]; dy_ev_peel; exact wTrOpk_comp_trExposure_indices
theorem trThm9Case2_opk_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case2_opk keysOpk k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case2_opk_trExposure_indices _ k
theorem trThm9Case2_opk_knows_block {k : Bytes} (hk : IsHandshakeBlock keysOpk k) : k.AttackerKnows trThm9Case2_opk :=
  have ho : wTrOpk_comp ≤ trThm9Case2_opk := by dsimp only [trThm9Case2_opk, compPqTr, compSpkTr, compIkTr]; dy_le
  have h6 := Trace.le_trans _ _ _ t6Opk_le_wTrOpk_comp ho
  respComp_knows (opkSk := some opkB) (Trace.le_trans _ _ _ t4_le_t6Opk h6) (ak_net (at?_mono h6 t6Opk_ek_at))
    (ak_net (at?_mono h6 t6Opk_ct_at)) (ak_net (at?_mono ho wTrOpk_comp_netOpk_at)) (.inl rfl) hk

@[expose] def trThm9Case3_opk : ExecTrace := invertTr (breakKEMTr (compSpkTr (compIkTr wTrOpk_comp "bob" ikB) "bob" spkB)) pqskB
theorem trThm9Case3_opk_reach : trThm9Case3_opk.Reachable reachability := respComp_kem_core wTrOpk_comp_reach t4_le_wTrOpk_comp
theorem trThm9Case3_opk_bobDone : trThm9Case3_opk.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 47 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le) wTrOpk_comp_bobDone_at
theorem trThm9Case3_opk_compIK : trThm9Case3_opk.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 54 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr]; dy_le) (append2_ev_at _ _ _ wTrOpk_comp_length)
theorem trThm9Case3_opk_compSPK : trThm9Case3_opk.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 56 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3_opk, invertTr, breakKEMTr]; dy_le) (append2_ev_at _ _ _ (by dsimp only [compIkTr]; simp only [dylean_trace_simps, wTrOpk_comp_length]))
theorem trThm9Case3_opk_brokenKEM : trThm9Case3_opk.EventLoggedAt PQXDHEvent.BrokenKEM 58 :=
  append2_ev_at _ _ _ (by dsimp only [compSpkTr, compIkTr]; simp only [dylean_trace_simps, wTrOpk_comp_length])
theorem trThm9Case3_opk_compOPK : trThm9Case3_opk.EventLoggedAt (PQXDHEvent.CompromisedOPK "bob" (dhPk opkB)) 42 :=
  eventLoggedAt_mono (by dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le) wTrOpk_comp_compOPK_at
theorem trThm9Case3_opk_compromise_indices : evIdx trThm9Case3_opk isCompromise = [42, 54, 56, 58] := by
  dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr, compIkTr]
  rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, wTrOpk_comp_compromise_indices]; simp only [dylean_trace_simps, wTrOpk_comp_length]; rfl
theorem trThm9Case3_opk_trExposure_indices : trEvIdx trThm9Case3_opk isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_ev_peel; exact wTrOpk_comp_trExposure_indices
theorem trThm9Case3_opk_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trThm9Case3_opk keysOpk k :=
  not_sessionStateExposed_of_no_trExposure trThm9Case3_opk_trExposure_indices _ k
theorem trThm9Case3_opk_knows_block {k : Bytes} (hk : IsHandshakeBlock keysOpk k) : k.AttackerKnows trThm9Case3_opk :=
  have ho : wTrOpk_comp ≤ trThm9Case3_opk := by dsimp only [trThm9Case3_opk, invertTr, breakKEMTr, compSpkTr, compIkTr]; dy_le
  have h6 := Trace.le_trans _ _ _ t6Opk_le_wTrOpk_comp ho
  respComp_knows (opkSk := some opkB) (Trace.le_trans _ _ _ t4_le_t6Opk h6) (ak_net (at?_mono h6 t6Opk_ek_at))
    (ak_net (at?_mono h6 t6Opk_ct_at)) (ak_net (at?_mono ho wTrOpk_comp_netOpk_at)) (.inr rfl) hk

/-! ### Witness Trace `trSessionExposedCKr` -/

@[expose] def trSessionExposedCKr : ExecTrace := exposeCkrTr t8 "alice" stA0 cA0
theorem trSessionExposedCKr_reach : trSessionExposedCKr.Reachable reachability :=
  exposeCkr_reach (stH := 30) (pk := dhPk spkB) t8_reach (at?_mono wTr_le_facts.1 t5_stA0_at) (by simp [findRecvChain, stA0, aliceSt, o1, cA0]; rfl)
theorem trSessionExposedCKr_aliceDone : trSessionExposedCKr.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (le_append2 wTr_le_facts.1 _ _) t5_aliceDone_at
theorem trSessionExposedCKr_bobDone : trSessionExposedCKr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 :=
  eventLoggedAt_mono (le_append2 (Trace.le_refl _) _ _) t8_bobDone_at
theorem trSessionExposedCKr_exposedCKr : trSessionExposedCKr.EventLoggedAt (TREvent.ExposedCKr (stA0.sessionInfo "alice") keys1.ck 0 1) 54 :=
  append2_ev_at _ _ _ t8_length
theorem trSessionExposedCKr_compromise_indices : evIdx trSessionExposedCKr isCompromise = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trSessionExposedCKr, exposeCkrTr]; dy_ev_peel; exact evIdx_t8_comp
theorem trSessionExposedCKr_noCompromise : NoCompromise trSessionExposedCKr := noCompromise_of_evIdx trSessionExposedCKr_compromise_indices
theorem trSessionExposedCKr_knows_ck : keys1.ck.AttackerKnows trSessionExposedCKr := ak_net (append2_snd_at _ _ _ rfl)

end Symbolic.Proofs.Tests.Shared.Composed.Adversary
