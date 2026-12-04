/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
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
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompRTag
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Gamma7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003

/-!
# Whole-Trace Symbolic `Explains` Refutation (`not_explains_real`) for `SignalMsgCanonicalMacCli`

Refutes `Explains interp r S g ss vis m2Events` under `CliSetupMatchesRealPinned setup (interp, W) r`
for arbitrary `S : OpaqueSymbolSemantics` using a MAC-aware attacker-knowledge fixpoint closure
`PubMac W L`:
- Honest `messageEncrypt` steps on Call 1 and Call 3 emit MACs only over wire terms in
  `W = {w | γ w = wire1M2Bytes ∨ γ w = wire3M2Bytes}`.
- Neither Bob's long-term identity key (`randTerm 5 32`) nor Alice's handshake ephemeral key
  (`randTerm tr₀.length 32`) is ever published (`L t ↔ t ≠ 5 ∧ t ≠ tr₀.length`), so Alice's root
  key and receive chain keys remain outside `PubMac W L`.
- Call 4 (`alice recv` on `in4M2Raw`) parses an attacker-known `TRSignalMsg` with
  `γ msg.wire = wire4M2Bytes ∉ {wire1M2Bytes, wire3M2Bytes}` whose MAC equals
  `computeMac (trMsgKeys pq seed).macKey _ _ msg.wire` for an unexposed symmetric chain seed
  `seed ∉ PubMac W L`, contradicting `PubMac.inv_computeMac`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse
open scoped DY.Libsignal.Composed
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent agree bobAgreement errToOption isCanonicalKey pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (preKeyWire parsePreKeyWire)
open DY.Libsignal.TripleRatchet (
  RecvChain TRSignalMsg TRState TREvent chainKeyAt computeMac consumeMessageKey createChain
  findRecvChain kdfCk parseTrSignalMsg recvChainFor setRecvChain trMsgKeys
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement (
  BundlePreKeyIds BytesMatchEntry DrawsMatch Explains Ghost GhostWF MatchesEventsAt
  OpaqueSymbolSemantics OutputsMatch PreKeyBundleLayoutMatches ProtocolSetup ReadsFaithfully
  RunMatches SendMatches Step StepsWF VisEntry aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis
  bundlePreKeyIds decVis ecKey encDraws encSendEntry gamma getMessageSentAt_attackerKnows kyberKey
  pendingPreKey pubBytes randTerm received rngEntry runSteps runWrapped sessionBaseKeys
  sessionHandshakeEvents setupTrace stepView
)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.Swarm.CREF (b1_NetE b1_RndE b1_StE b1_EvE b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4)
open Symbolic.Proofs.Swarm.UA.XlateSteps (invisible_eq_network network_preCond stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (
  EvC EvP EvT NetE RndE Runs StP StT aliceOut aliceSt aliceTr aliceTrOpt bobOut bobSt0 encMsg encSt
  ratchetState rnd skipTr
)
open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra (
  concat_inj dhPk_inj kdfExtract_inj kemDecap_eq_some_iff kemEncap_snd_inj x25519Key_dhPk
)
open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure (
  baseAttackerKnows_append_cEv baseAttackerKnows_append_ev baseAttackerKnows_append_net
  baseAttackerKnows_append_rnd baseAttackerKnows_append_trEv rndTerm rndTerm_inj
)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge (runMatches_filter_send_send)
open Symbolic.BugInjection.Proofs.Common443.CompRTag (sha256With_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.Swarm.COMPOSED.CompTrace (baseAttackerKnows_append_pqSt baseAttackerKnows_append_trSt)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (setupTrace_false_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  gamma'_kemEncap_fst_real gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz
  gamma_trunc8 hmacSha256Fast interp_x25519Pub_real
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003 (
  preKeyWire_msg_inj_7003 runSteps_invisible_at?_nonNet runSteps_invisible_at?_pqxdhState
  runSteps_invisible_at?_trState runSteps_invisible_bobDoneBaseKeys runSteps_invisible_getEventAt_comp
  runSteps_invisible_getEventAt_pqxdh
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (setupTrace_eq_t4)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (
  append_inj_of_right_len at?_append_other_eq at?_append_same_eq at?_ge_length_eq
  bind_some_inv drs_outs_of_stepView_send encTrCl forall₂_append_inv
  getEntry_some_inv getKey_some_inv getLocalState_tr_some_inv getMessageSentAt_of_at?_net
  ghostWF_append guard_some_inv if_neg' if_pos' isSome_iff_exists kyberKey_inj length_append_eq
  lookupIdentity_some_inv matchesEventsAt_run_exit0_inv messageEncrypt_pin_aux
  receiveMessage_some_inv receiveSignalMsg_some_inv setupTr4_bobDone_nil setupTr4_compEvent_none
  setupTr4_pqxdhEvent_eq setupTr4_pqxdhState_eq setupTr4_trState_none stepsWF_append
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (
  aliceTr_bobDone_eq aliceTr_pqxdhState_eq bobTr0 encTrCl_bobDone_eq encTrCl_compEvent_eq
  encTrCl_pqxdhEvent_eq encTrCl_pqxdhState_eq
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (
  NoSkippedKeys aliceTr_compEvent_eq aliceTr_pqxdhEvent_eq aliceTr_trState_eq bobTr0_trState_eq
  encTrCl_trState_eq noSkippedKeys_aliceTr noSkippedKeys_bobTr0 noSkippedKeys_encTrCl
  noSkippedKeys_runSteps_invisible noSkippedKeys_setupTr4 not_messageDecryptSkipped_of_noSkippedKeys
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  body3M2Bytes body4M2Bytes bun0Bytes bun0Raw bun0Raw_eq checkPreKey7003_m2
  coins0Bytes coins0Raw_eq coins1Raw_eq coins2Bytes coins2Raw_eq coins3M2Raw_eq coins4M2Raw_eq
  ek0Bytes ent0Bytes ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 in4M2Bytes in4M2Raw in4M2Raw_eq in4M2_split_eq
  kyberCt0Bytes m2Events mac1M2Bytes mac3M2Bytes msg1M2Bytes out0Raw out1M2Bytes out1M2Raw
  out1M2Raw_eq out1M2_preKeyWire_eq out3M2Bytes out3M2Raw out3M2Raw_eq out3M2_split_eq peerAddrAlice
  peerAddrBob pt1M2Raw pt3M2Raw wire1M2Bytes wire3M2Bytes wire4M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (
  bun0_props coins_slice_props kyber_encaps_7003 kyber_lengths_7003 x25519_pub_facts
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-! ## 1. MAC-Aware Attacker-Knowledge Closure `PubMac W L` -/

private inductive PubMac (W : Bytes → Prop) (L : Nat → Prop) : Bytes → Prop where
  | rand {t n : Nat} (h : L t) : PubMac W L (rndTerm t n)
  | literal (bs : ByteArray) : PubMac W L (Literal.literalToBytes bs)
  | cat {l r : Bytes} (hl : PubMac W L l) (hr : PubMac W L r) : PubMac W L (Concat.concat l r)
  | kdf {s m : Bytes} (hs : PubMac W L s) (hm : PubMac W L m) : PubMac W L (KdfExtract.kdfExtract s m)
  | trunc {m : Bytes} (hm : PubMac W L m) : PubMac W L (Trunc.trunc8 m)
  | honestMac {mk ikS ikR w : Bytes} (hw : W w) : PubMac W L (computeMac mk ikS ikR w)
  | trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
      (hrk : PubMac W L rk) (hct : PubMac W L ct) (hpq : PubMac W L pq) :
      PubMac W L (TrWire.trWireMsg v rk c pc ct pq ev)
  | enc {k iv m : Bytes} (hm : PubMac W L m) : PubMac W L (SymEnc.symEnc k iv m)
  | var {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : PubMac W L key) :
      PubMac W L ((({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes)).pack)
  | dhPub (sk : Bytes) : PubMac W L (DiffieHellman.dhPk sk)
  | dhSk (sk pk : Bytes) (h : PubMac W L sk) :
      PubMac W L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)
  | dhPeer (sk s : Bytes) (h : PubMac W L s) :
      PubMac W L ((({ sk := sk, pk := DiffieHellman.dhPk s } : DiffieHellman.Dh.SubF Bytes)).pack)
  | kemPub (sk : Bytes) : PubMac W L (PQKem.kemPk sk)
  | encap (pk e : Bytes) : PubMac W L (PQKem.kemEncap pk e).1
  | ss {pk e : Bytes} (hpk : PubMac W L pk) (he : PubMac W L e) : PubMac W L (PQKem.kemEncap pk e).2
  | ssKey {sk : Bytes} (e : Bytes) (h : PubMac W L sk) :
      PubMac W L (PQKem.kemEncap (PQKem.kemPk sk) e).2
  | rejKey {sk ct : Bytes} (hsk : PubMac W L sk) (hct : PubMac W L ct) :
      PubMac W L ((({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes)).pack)
  | vkPub (sk : Bytes) : PubMac W L (Signature.vk sk)
  | sig (sk nonce msg : Bytes) : PubMac W L (Signature.sign sk nonce msg)
  | spqrInit {authKey params : Bytes} (hk : PubMac W L authKey) (hp : PubMac W L params) :
      PubMac W L (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) :
      PubMac W L (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : PubMac W L st) (hc : PubMac W L coins) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)).pack)
  | spqrSendKey (st coins : Bytes) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes)).pack)
  | spqrSendMsg (st coins : Bytes) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes)).pack)
  | spqrRecvState {st msg : Bytes} (hst : PubMac W L st) (hm : PubMac W L msg) :
      PubMac W L ((({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes)).pack)
  | spqrRecvKey (st msg : Bytes) :
      PubMac W L ((({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes)).pack)

section PubMacInversions
unseal DY.Bytes

variable {W : Bytes → Prop} {L : Nat → Prop}

private theorem PubMac.inv_rand {t n : Nat} (h : PubMac W L (rndTerm t n)) : L t := by
  generalize hq : rndTerm t n = q at h
  cases h with
  | rand hr => obtain ⟨rfl, rfl⟩ := rndTerm_inj hq; exact hr
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_cat {l r : Bytes} (h : PubMac W L (Concat.concat l r)) :
    PubMac W L l ∧ PubMac W L r := by
  generalize hq : Concat.concat l r = q at h
  cases h with
  | cat hl hr => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hl, hr⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_kdf {s m : Bytes} (h : PubMac W L (KdfExtract.kdfExtract s m)) :
    PubMac W L s ∧ PubMac W L m := by
  generalize hq : KdfExtract.kdfExtract s m = q at h
  cases h with
  | kdf hs hm => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact ⟨hs, hm⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_computeMac {mk ikS ikR w : Bytes}
    (h : PubMac W L (computeMac mk ikS ikR w)) : PubMac W L mk ∨ W w := by
  generalize hq : computeMac mk ikS ikR w = q at h
  cases h with
  | trunc hm =>
    have hv := congrArg (fun b : Bytes => b.view? Trunc.Trunc8.SubF) hq
    simp only [computeMac, Trunc.trunc8, Trunc.CanTrunc8.trunc8, BytesView.view_pack,
      Option.some.injEq, Trunc.Trunc8.SubF.mk.injEq] at hv
    rw [← hv] at hm
    exact .inl (PubMac.inv_kdf hm).1
  | honestMac hw' =>
    have hv := congrArg (fun b : Bytes => b.view? Trunc.Trunc8.SubF) hq
    simp only [computeMac, Trunc.trunc8, Trunc.CanTrunc8.trunc8, BytesView.view_pack,
      Option.some.injEq, Trunc.Trunc8.SubF.mk.injEq] at hv
    have hc1 := (kdfExtract_inj hv).2
    have hc2 := (concat_inj hc1).2
    have hw_eq := (concat_inj hc2).2
    exact .inr (hw_eq ▸ hw')
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_dhPack {sk pk : Bytes}
    (h : PubMac W L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)) :
    PubMac W L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ PubMac W L s := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack = q at h
  cases h with
  | dhSk _ _ hsk =>
    have hv := congrArg (fun b : Bytes => b.view? DiffieHellman.Dh.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv; exact .inl hsk
  | dhPeer _ s hs =>
    have hv := congrArg (fun b : Bytes => b.view? DiffieHellman.Dh.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv; exact .inr ⟨s, rfl, hs⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
    {ev : TrWire.EncodingVariation} (h : PubMac W L (TrWire.trWireMsg v rk c pc ct pq ev)) :
    PubMac W L rk ∧ PubMac W L ct ∧ PubMac W L pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | trWire hrk hct hpq =>
    have hv := congrArg (fun b : Bytes => b.view? TrWire.TrWireMsg.SubF) hq
    simp only [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg, BytesView.view_pack,
      Option.some.injEq, TrWire.TrWireMsg.SubF.mk.injEq] at hv
    obtain ⟨_, rfl, _, _, rfl, rfl, _⟩ := hv; exact ⟨hrk, hct, hpq⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_enc {k iv m : Bytes} (h : PubMac W L (SymEnc.symEnc k iv m)) :
    PubMac W L m := by
  generalize hq : SymEnc.symEnc k iv m = q at h
  cases h with
  | enc hm =>
    have hv := congrArg (fun b : Bytes => b.view? SymEnc.Enc.SubF) hq
    simp only [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc, BytesView.view_pack,
      Option.some.injEq, SymEnc.Enc.SubF.mk.injEq] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact hm
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_variant {x : X25519.Variant.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | var _ hkey =>
    have hv := congrArg (fun b : Bytes => b.view? X25519.Variant.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq] at hv
    cases x; cases hv; exact hkey
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_spqrInitPack {x : Spqr.InitState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.authKey ∧ PubMac W L x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrInit hk hp =>
    have hv := congrArg (fun b : Bytes => b.view? Spqr.InitState.SubF) hq
    simp only [Spqr.spqrInit, BytesView.view_pack, Option.some.injEq] at hv
    cases x; cases hv; exact ⟨hk, hp⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_spqrSendStatePack {x : Spqr.SendState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.st ∧ PubMac W L x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrSendState hst hc =>
    have hv := congrArg (fun b : Bytes => b.view? Spqr.SendState.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq] at hv
    cases x; cases hv; exact ⟨hst, hc⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem PubMac.inv_spqrRecvStatePack {x : Spqr.RecvState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.st ∧ PubMac W L x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrRecvState hst hm =>
    have hv := congrArg (fun b : Bytes => b.view? Spqr.RecvState.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq] at hv
    cases x; cases hv; exact ⟨hst, hm⟩
  | _ =>
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at hq
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)

end PubMacInversions

section PubMacDerived

variable {W : Bytes → Prop} {L : Nat → Prop}

private theorem PubMac.dh {pk sk : Bytes} (hsk : PubMac W L sk) :
    PubMac W L (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 _
    split
    · exact .dhSk sk (DiffieHellman.dhPk sk2) hsk
    · exact .dhPeer sk2 sk hsk
  · exact .dhSk sk pk hsk

private theorem PubMac.inv_dh {pk sk : Bytes} (h : PubMac W L (DiffieHellman.dh pk sk)) :
    PubMac W L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ PubMac W L s := by
  revert h
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  have hp := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  cases hv : pk.view? DiffieHellman.DhPk.SubF with
  | none => intro h; exact PubMac.inv_dhPack h
  | some x =>
    rw [hv] at hp; rcases x with ⟨sk2⟩; dsimp only; intro h
    split at h
    · rcases PubMac.inv_dhPack h with h1 | ⟨s, hs, h2⟩
      · exact .inl h1
      · exact .inr ⟨s, by rw [← hp]; exact hs, h2⟩
    · rcases PubMac.inv_dhPack h with h1 | ⟨s, hs, h2⟩
      · exact .inr ⟨sk2, hp.symm, h1⟩
      · have := dhPk_inj hs; subst this; exact .inl h2

private theorem PubMac.normalizeX25519Key {pk : Bytes} (h : PubMac W L pk) :
    PubMac W L (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key
  have hp := Bytes.pack_view? X25519.Variant.SubF pk
  cases hv : pk.view? X25519.Variant.SubF with
  | none => exact h
  | some _ => rw [hv] at hp; rw [← hp] at h; exact PubMac.inv_variant h

private theorem PubMac.x25519TorsionVariant {key : Bytes} (v : Fin 4) (t : Fin 8)
    (h : PubMac W L key) : PubMac W L (X25519.x25519TorsionVariant key v t) := by
  dsimp [X25519.x25519TorsionVariant]
  split
  · exact PubMac.normalizeX25519Key h
  · exact .var v (PubMac.normalizeX25519Key h)

private theorem PubMac.spqrSendKey_of (st coins : Bytes) :
    PubMac W L (Spqr.spqrSend st coins).2.1 := by
  unfold Spqr.spqrSend; dsimp only
  cases st.view? Spqr.InitState.SubF with
  | none => exact .spqrSendKey st coins
  | some x => exact .spqrChainKey x.authKey x.params (Spqr.encodeSpqrIndexTerm 1)

private theorem PubMac.spqrSendMsg_of (st coins : Bytes) :
    PubMac W L (Spqr.spqrSend st coins).2.2 :=
  .spqrSendMsg st coins

private theorem PubMac.spqrRecvState_of {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) (hst : PubMac W L st) (hm : PubMac W L msg) :
    PubMac W L r.1 := by
  rw [Spqr.spqrRecv_state st msg idx r hrecv]
  exact .spqrRecvState hst hm

private theorem PubMac.spqrRecvKey_of {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) : PubMac W L r.2 := by
  unfold Spqr.spqrRecv at hrecv
  split at hrecv
  · cases hrecv
  · cases hv : st.view? Spqr.InitState.SubF with
    | none =>
      rw [hv] at hrecv; injection hrecv with hrecv'; subst hrecv'
      exact .spqrRecvKey st msg
    | some x =>
      rw [hv] at hrecv; rcases x with ⟨authKey, params⟩; dsimp only at hrecv
      cases hd : Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some _ =>
        rw [hd] at hrecv; injection hrecv with hrecv'; subst hrecv'; dsimp only
        split
        · exact .literal _
        · exact .spqrChainKey authKey _ (Spqr.encodeSpqrIndexTerm idx)

private theorem PubMac.attackerKnowledge_implies (W : Bytes → Prop) (L : Nat → Prop) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (PubMac W L) := by
  change SubAttackerKnowledge.Implies DY.Libsignal.Composed.attackerKnowledge (PubMac W L)
  dsimp [DY.Libsignal.Composed.attackerKnowledge]
  apply SubAttackerKnowledge.combine.implies
  rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hlt⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Random.attackerKnowledge]
    intro b hb
    rw [DY.Random.attKnowsRand_pred] at hb
    exact hb.elim
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Literal.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | n, hlt'⟩
    · intro b hb
      dsimp [Literal.attackerKnowledge.internal] at hb
      rw [DY.Literal.literalToBytes.attackerKnowledge_pred] at hb
      rcases hb with ⟨bs, rfl⟩; exact .literal bs
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Concat.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | _ | n, hlt'⟩
    · intro b hb
      dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.concat.attackerKnowledge_pred] at hb
      rcases hb with ⟨lhs, rhs, rfl, hlhs, hrhs⟩; exact .cat hlhs hrhs
    · intro b hb
      dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.splitLeft.attackerKnowledge_pred] at hb
      rcases hb with ⟨inp, rhs, i, hsplit, hinp⟩
      exact (PubMac.inv_cat (Concat.concat_split inp i b rhs hsplit.symm ▸ hinp)).1
    · intro b hb
      dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.splitRight.attackerKnowledge_pred] at hb
      rcases hb with ⟨inp, lhs, i, hsplit, hinp⟩
      exact (PubMac.inv_cat (Concat.concat_split inp i lhs b hsplit.symm ▸ hinp)).2
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DiffieHellman.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | n, hlt'⟩
    · intro b hb
      dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, rfl, _⟩; exact .dhPub sk
    · intro b hb
      dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dh.attackerKnowledge_pred] at hb
      rcases hb with ⟨pk, sk, rfl, _, hsk⟩; exact PubMac.dh hsk
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, KdfExtract.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | n, hlt'⟩
    · intro b hb
      dsimp [KdfExtract.attackerKnowledge.internal] at hb
      rw [DY.KdfExtract.kdfExtract.attackerKnowledge_pred] at hb
      rcases hb with ⟨salt, ikm, rfl, hsalt, hikm⟩; exact .kdf hsalt hikm
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, SymEnc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | n, hlt'⟩
    · rintro b ⟨k, iv, msg, rfl, _, _, hmsg⟩; exact .enc hmsg
    · rintro b ⟨key, iv, ct, hdec, _, _, hct⟩
      dsimp [SymEnc.symDec, SymEnc.CanSymEnc.symDec] at hdec
      have hp := Bytes.pack_view? SymEnc.Enc.SubF ct
      cases hv : ct.view? SymEnc.Enc.SubF with
      | none => rw [hv] at hdec; cases hdec
      | some x =>
        rw [hv] at hdec hp; rcases x with ⟨k', iv', msg'⟩; dsimp only at hdec hp
        split at hdec
        · injection hdec with hdec'; subst hdec'; rw [← hp] at hct; exact PubMac.inv_enc hct
        · cases hdec
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Trunc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | n, hlt'⟩
    · rintro b ⟨m, rfl, hm⟩; exact .trunc hm
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, X25519.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | n, hlt'⟩
    · rintro b ⟨key, v, t, rfl, hkey⟩; exact PubMac.x25519TorsionVariant v t hkey
    · rintro b ⟨x, hpack, rfl⟩; exact PubMac.inv_variant hpack
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, PQKem.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | _ | _ | _ | n, hlt'⟩
    · rintro b ⟨sk, rfl, _⟩; exact .kemPub sk
    · rintro b ⟨pk, e, _, heq, _, _⟩
      have hb : b = (PQKem.kemEncap pk e).1 := congrArg Prod.fst heq
      rw [hb]; exact .encap pk e
    · rintro b ⟨pk, e, _, heq, hpk, he⟩
      have hb : b = (PQKem.kemEncap pk e).2 := congrArg Prod.snd heq
      rw [hb]; exact .ss hpk he
    · rintro b ⟨sk, ct, hdec, hsk, _⟩
      obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp hdec.symm
      exact .ssKey e hsk
    · rintro b ⟨sk, ct, rfl, hsk, hct⟩; exact .rejKey hsk hct
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Signature.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | n, hlt'⟩
    · intro b hb
      dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.vk.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, rfl, _⟩; exact .vkPub sk
    · intro b hb
      dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.sign.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, nonce, msg, rfl, _, _, _⟩; exact .sig sk nonce msg
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Spqr.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hlt'⟩
    · rintro b ⟨authKey, params, rfl, hk, hp⟩; exact .spqrInit hk hp
    · rintro b ⟨authKey, params, idx, rfl, _, _, _⟩; exact .spqrChainKey authKey params idx
    · rintro b ⟨st, coins, rfl, hst, hc⟩; exact .spqrSendState hst hc
    · rintro b ⟨st, coins, rfl, _, _⟩; exact PubMac.spqrSendKey_of st coins
    · rintro b ⟨st, coins, rfl, _, _⟩; exact .spqrSendMsg st coins
    · rintro b ⟨st, msg, idx, r, hrecv, rfl, hst, hm⟩; exact PubMac.spqrRecvState_of hrecv hst hm
    · rintro b ⟨st, msg, idx, r, hrecv, rfl, _, _⟩; exact PubMac.spqrRecvKey_of hrecv
    · rintro b (⟨x, hpack, rfl | rfl⟩ | ⟨x, hpack, rfl | rfl⟩ | ⟨x, hpack, rfl | rfl⟩)
      · exact (PubMac.inv_spqrInitPack hpack).1
      · exact (PubMac.inv_spqrInitPack hpack).2
      · exact (PubMac.inv_spqrSendStatePack hpack).1
      · exact (PubMac.inv_spqrSendStatePack hpack).2
      · exact (PubMac.inv_spqrRecvStatePack hpack).1
      · exact (PubMac.inv_spqrRecvStatePack hpack).2
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, TrWire.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies
    rintro ⟨_ | _ | n, hlt'⟩
    · rintro b ⟨⟨v, rk, c, pc, ct, pq, ev⟩, rfl, hrk, hct, hpq⟩; exact .trWire hrk hct hpq
    · rintro b ⟨⟨v, rk, c, pc, ct, pq, ev⟩, hw, hmem⟩
      obtain ⟨hrk, hct, hpq⟩ := PubMac.inv_trWire hw
      rcases hmem with rfl | rfl | rfl <;> assumption
    · omega
  · omega

private def NetPubMac (W : Bytes → Prop) (L : Nat → Prop) (tr : ExecTrace) : Prop :=
  ∀ y, tr.BaseAttackerKnows y → PubMac W L y

private theorem PubMac.of_attackerKnows {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    (hnet : NetPubMac W L tr) {x : Bytes} (hk : x.AttackerKnows tr) : PubMac W L x := by
  refine Bytes.AttackerKnows.is_least_fixpoint (PubMac W L) x tr
    (PubMac.attackerKnowledge_implies W L) (fun y hy => ?_) hk
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1,
    SubAttackerKnowledge.fromPred] at hy
  exact hnet y hy

private theorem PubMac.not_rand {t n : Nat} (h : ¬ L t) : ¬ PubMac W L (rndTerm t n) :=
  fun hp => h (PubMac.inv_rand hp)

private theorem PubMac.not_agree {ikB ek : Bytes}
    (hek : ¬ PubMac W L ek) (hikB : ¬ PubMac W L ikB) :
    ¬ PubMac W L (agree (DiffieHellman.dhPk ikB) ek) := by
  intro h; unfold agree at h; rw [x25519Key_dhPk] at h
  rcases PubMac.inv_dh h with h1 | ⟨s, hs, h2⟩
  · exact hek h1
  · obtain rfl := dhPk_inj hs; exact hikB h2

private theorem PubMac.not_pqxdhIkm {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes}
    (h2 : ¬ PubMac W L d2) : ¬ PubMac W L (pqxdhIkm d1 d2 d3 d4 ss) := by
  intro h; unfold pqxdhIkm at h
  exact h2 (PubMac.inv_cat (PubMac.inv_cat (PubMac.inv_cat h).2).2).1

private theorem PubMac.not_pqxdhKdf_rk {ikm : Bytes} (h : ¬ PubMac W L ikm) :
    ¬ PubMac W L (pqxdhKdf ikm).rk := by
  intro hp
  change PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract _ ikm) _) at hp
  exact h (PubMac.inv_kdf (PubMac.inv_kdf hp).1).2

private theorem PubMac.not_pqxdhKdf_ck {ikm : Bytes} (h : ¬ PubMac W L ikm) :
    ¬ PubMac W L (pqxdhKdf ikm).ck := by
  intro hp
  change PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract _ ikm) _) at hp
  exact h (PubMac.inv_kdf (PubMac.inv_kdf hp).1).2

private theorem PubMac.not_createChain_fst {rk : Bytes} (theirPk ourSk : Bytes)
    (h : ¬ PubMac W L rk) : ¬ PubMac W L (createChain rk theirPk ourSk).1 := by
  intro hp
  change PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract rk _) _) at hp
  exact h (PubMac.inv_kdf (PubMac.inv_kdf hp).1).1

private theorem PubMac.not_createChain_snd {rk : Bytes} (theirPk ourSk : Bytes)
    (h : ¬ PubMac W L rk) : ¬ PubMac W L (createChain rk theirPk ourSk).2 := by
  intro hp
  change PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract rk _) _) at hp
  exact h (PubMac.inv_kdf (PubMac.inv_kdf hp).1).1

private theorem PubMac.not_kdfCk_fst {ck : Bytes} (h : ¬ PubMac W L ck) :
    ¬ PubMac W L (kdfCk ck).1 := by
  intro hp; change PubMac W L (KdfExtract.kdfExtract ck _) at hp
  exact h (PubMac.inv_kdf hp).1

private theorem PubMac.not_kdfCk_snd {ck : Bytes} (h : ¬ PubMac W L ck) :
    ¬ PubMac W L (kdfCk ck).2 := by
  intro hp; change PubMac W L (KdfExtract.kdfExtract ck _) at hp
  exact h (PubMac.inv_kdf hp).1

private theorem PubMac.not_chainKeyAt {ck : Bytes} (h : ¬ PubMac W L ck) (n : Nat) :
    ¬ PubMac W L (chainKeyAt ck n) := by
  induction n generalizing ck with
  | zero => exact h
  | succ n ih => exact ih (PubMac.not_kdfCk_fst h)

private theorem PubMac.not_trMsgKeys_macKey {seed : Bytes} (pqSalt : Bytes)
    (h : ¬ PubMac W L seed) : ¬ PubMac W L (trMsgKeys pqSalt seed).macKey := by
  intro hp
  change PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract pqSalt seed) _) at hp
  exact h (PubMac.inv_kdf (PubMac.inv_kdf hp).1).2

end PubMacDerived

/-! ## 2. Trace Preservation Lemmas for `NetPubMac W L` -/

private theorem baseAttackerKnows_append_stT (tr : ExecTrace)
    (ls : PersistentLocalState.LocalState TRState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PersistentGlobalState.State.ExecEntryT.mk ls)) b ↔
      Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_trSt tr ls.participant ls.state b

private theorem baseAttackerKnows_append_stP (tr : ExecTrace)
    (ls : PersistentLocalState.LocalState PQXDHState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PersistentGlobalState.State.ExecEntryT.mk ls)) b ↔
      Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_pqSt tr ls.participant ls.state b

private theorem netPubMac_setupTr4 (W : Bytes → Prop) (L : Nat → Prop) :
    NetPubMac W L (b1_setupTr4 "alice" "bob") := by
  intro y hy
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE at hy
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_stP,
    DY.Trace.BaseAttackerKnows_eq_1, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .sig _ _ _
  · exact .kemPub _
  · exact .sig _ _ _
  · exact .dhPub _
  · exact .vkPub _
  · exact .dhPub _
  · exact .vkPub _
  · exact .dhPub _

private theorem network_next_eq (msg : Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  dsimp only [Step.next, Step.toInput]
  erw [stepIn_next]
  exact (Runs.sendMessage tr msg).2

private theorem netPubMac_and_len_runSteps_invisible {W : Bytes → Prop} {L : Nat → Prop} :
    ∀ {pre : List Step} {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      StepsWF pre tr →
      NetPubMac W L tr →
      NetPubMac W L (runSteps pre tr) ∧ tr.length ≤ (runSteps pre tr).length
  | [], tr, _, _, hnet => ⟨hnet, Nat.le_refl _⟩
  | s :: pre, tr, hinv, ⟨hpre, _, hswf⟩, hnet => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s (List.mem_cons_self ..))
    rw [network_preCond] at hpre
    have hmsg : PubMac W L msg := PubMac.of_attackerKnows hnet hpre
    have hnext : (Step.network msg).next tr = tr.append (NetE msg) := network_next_eq msg tr
    have hnet' : NetPubMac W L ((Step.network msg).next tr) := by
      rw [hnext]
      intro y hy
      rw [NetE, baseAttackerKnows_append_net] at hy
      rcases hy with rfl | hy'
      · exact hmsg
      · exact hnet y hy'
    have hlen1 : tr.length ≤ ((Step.network msg).next tr).length := by
      rw [hnext, length_append_eq]; omega
    obtain ⟨hnet_end, hlen_end⟩ := netPubMac_and_len_runSteps_invisible
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hswf hnet'
    exact ⟨hnet_end, Nat.le_trans hlen1 hlen_end⟩

private theorem netPubMac_aliceTr {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {ikA ikB spk pqpk : Bytes} (hnet : NetPubMac W L tr) :
    NetPubMac W L (aliceTr tr "alice" "bob" ikA ikB spk pqpk) := by
  intro y hy
  unfold aliceTr aliceTrOpt at hy
  simp only [NetE, RndE, EvP, EvT, EvC, StT,
    baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_trEv,
    baseAttackerKnows_append_cEv, baseAttackerKnows_append_stT] at hy
  rcases hy with rfl | rfl | hy'
  · exact .encap pqpk _
  · exact .dhPub _
  · exact hnet y hy'

private theorem netPubMac_encTrCl {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {me : Participant} {stH : Nat} {st : TRState} {cl : Nat}
    (hnet : NetPubMac W L tr) (hpt : L tr.length)
    (hw : W (DY.Libsignal.TripleRatchet.trHonestWireMsg (DiffieHellman.dhPk st.dhs) st.ns st.pn
      (SymEnc.symEnc
        (trMsgKeys (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (kdfCk st.cks).2).cipherKey
        (trMsgKeys (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (kdfCk st.cks).2).iv
        (randTerm tr.length 32))
      (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.2)) :
    NetPubMac W L (encTrCl tr me stH st cl) := by
  intro y hy
  unfold encTrCl at hy
  simp only [NetE, RndE, EvT, StT,
    baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_trEv, baseAttackerKnows_append_stT] at hy
  rcases hy with rfl | rfl | hy'
  · unfold encMsg
    refine .cat (.trWire (.dhPub _) (.enc (.rand hpt)) (PubMac.spqrSendMsg_of _ _)) ?_
    exact .honestMac hw
  · exact PubMac.spqrSendKey_of _ _
  · exact hnet y hy'

private theorem netPubMac_bobTr0 {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {ek ct : Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {msg : TRSignalMsg}
    {seed pq m key : Bytes} {st' stOut : TRState} {c : RecvChain} {spqr' : Bytes} {idx : UInt32}
    (hnet : NetPubMac W L tr)
    (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet idx = some (spqr', key)) :
    NetPubMac W L (bobTr0 tr ek ct keys msg seed pq m key st' stOut c) := by
  intro y hy
  unfold bobTr0 at hy
  simp only [NetE, RndE, EvP, EvT, EvC, StT,
    baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_trEv,
    baseAttackerKnows_append_cEv, baseAttackerKnows_append_stT] at hy
  rcases hy with rfl | hy'
  · exact PubMac.spqrRecvKey_of hrecv
  · exact hnet y hy'

/-! ## 3. Parametric Step Inversions & Wire-Pinning Helpers -/

private theorem setupTrace_eq_b1 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = b1_setupTr4 "alice" "bob" := by
  rw [setupTrace_eq_t4 ha hb hopk, ← setupTrace_false_eq]
  exact Symbolic.Swarm.CREF.b1_setupTrace_eq _ (by show ("alice" : String) ≠ "bob"; decide)

private theorem setupTr4_length : (b1_setupTr4 "alice" "bob").length = 22 := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  simp only [length_append_eq]
  have hnil : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]

private theorem drawsMatch_aliceDraws_ek_ent
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {done : Option Nat} {t₀ : Nat} {vis : List VisEntry}
    (hgwf : GhostWF g vis)
    (hsub : ∀ v ∈ aliceDraws done [randTerm t₀ 32, randTerm (t₀ + 1) 32, randTerm (t₀ + 2) 32],
      v ∈ vis)
    (hdm : DrawsMatch interp r S g
      (aliceDraws done [randTerm t₀ 32, randTerm (t₀ + 1) 32, randTerm (t₀ + 2) 32]) coins0Bytes) :
    gamma interp S g (randTerm t₀ 32) = ek0Bytes ∧
    gamma interp S g (randTerm (t₀ + 1) 32) = ent0Bytes := by
  set ek := randTerm t₀ 32
  set ent := randTerm (t₀ + 1) 32
  set dhs := randTerm (t₀ + 2) 32
  obtain ⟨pieces, _, hpref, hf2⟩ := hdm
  dsimp only [aliceDraws, List.take] at hf2 hsub
  rcases pieces with _ | ⟨p0, pcs_tail⟩
  · cases hf2
  cases hf2 with
  | cons hbm0 hf2_rest =>
    obtain ⟨pcs_mid, pcs_end, htail, hf_mid, hf_end⟩ := forall₂_append_inv hf2_rest
    subst htail
    rcases pcs_end with _ | ⟨p33, _ | ⟨_, _⟩⟩
    · cases hf_end
    · cases hf_end with
      | cons hbm33 hf_nil =>
        cases hf_nil
        have hp0_eq : p0 = gamma interp S g ek := by
          dsimp only [BytesMatchEntry, rngEntry, List.map] at hbm0
          exact (List.cons.inj hbm0.2).1.symm
        have hp33_eq : p33 = gamma interp S g dhs := by
          dsimp only [BytesMatchEntry, rngEntry, List.map] at hbm33
          exact (List.cons.inj hbm33.2).1.symm
        have hp0_len : p0.length = 32 := by
          rw [hp0_eq, gamma_randTerm_nz interp S g (by decide)]
          exact hgwf.1 (rngEntry ek) (hsub _ (by simp)) rfl t₀ 32 (by decide) (by simp [rngEntry, ek])
        have hp33_len : p33.length = 32 := by
          rw [hp33_eq, gamma_randTerm_nz interp S g (by decide)]
          exact hgwf.1 ({ rngEntry dhs with anchor := done }) (hsub _ (by simp)) rfl (t₀ + 2) 32
            (by decide) (by simp [rngEntry, dhs])
        have hmid_len : pcs_mid.length = 32 := hf_mid.length_eq.trans (by simp [DY.Libsignal.Composed.Refinement.kyberCoinEntries])
        have hmid_each : ∀ i (hi : i < 32),
            (pcs_mid[i]'(hmid_len ▸ hi)).length = 4 ∧
            (pcs_mid[i]'(hmid_len ▸ hi)).head? = (gamma interp S g ent)[i]? := by
          intro i hi
          have hrel := (List.forall₂_iff_get.mp hf_mid).2 i (hmid_len ▸ hi) (by simp [DY.Libsignal.Composed.Refinement.kyberCoinEntries, hi])
          simp only [List.get_eq_getElem, DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.getElem_map, List.getElem_range] at hrel
          obtain ⟨_, h4, t', ht', _, hhd⟩ := hrel
          have ht'_eq : t' = ent := List.singleton_injective ht'.symm
          subst ht'_eq
          exact ⟨h4, hhd⟩
        have hflat_mid_len : pcs_mid.flatten.length = 128 := by
          have hmap : pcs_mid.map List.length = List.replicate 32 4 :=
            List.ext_getElem (by simp [hmid_len]) (fun i h1 _ => by
              rw [List.getElem_map, List.getElem_replicate]
              exact (hmid_each i (by simpa [hmid_len] using h1)).1)
          rw [List.length_flatten, hmap, List.sum_replicate_nat]
        obtain ⟨extra, hcoins_eq⟩ := hpref
        have hextra_nil : extra = [] := by
          have hlen := congrArg List.length hcoins_eq
          simp only [List.flatten_cons, List.flatten_append, List.flatten_singleton,
            List.length_append, hp0_len, hflat_mid_len, hp33_len, coins_slice_props.1] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hextra_nil
        rw [List.append_nil, List.flatten_cons, List.flatten_append, List.flatten_singleton] at hcoins_eq
        have hp0_val : p0 = ek0Bytes := by
          have htk := congrArg (List.take 32) hcoins_eq
          rw [List.take_left' hp0_len, coins_slice_props.2.1] at htk
          exact htk
        have hent_len : (gamma interp S g ent).length = 32 := by
          rw [gamma_randTerm_nz interp S g (by decide)]
          have hmem_kc : (⟨.rng, [ent], .kyberCoin 0, none⟩ : VisEntry) ∈
              aliceDraws done [ek, ent, dhs] := by
            simp [aliceDraws, DY.Libsignal.Composed.Refinement.kyberCoinEntries]
          exact hgwf.1 _ (hsub _ hmem_kc) rfl (t₀ + 1) 32 (by decide) (by simp [ent])
        have hent_val : gamma interp S g ent = ent0Bytes := by
          rw [← coins_slice_props.2.2.1]
          refine List.ext_getElem (by simp [hent_len]) fun j h1 h2 => ?_
          rw [List.getElem_ofFn]
          have hj32 : j < 32 := by simpa [hent_len] using h1
          obtain ⟨_, hhd_j⟩ := hmid_each j hj32
          rw [List.getElem?_eq_getElem h1] at hhd_j
          have htake_drop : ∀ (k : Nat) (xs : List HwBytes),
              (∀ p ∈ xs, p.length = 4) → ∀ (hk : k < xs.length) (h : 4 * k < xs.flatten.length),
              some (xs.flatten[4 * k]'h) = (xs[k]'hk).head? := by
            intro k xs hall hk hlt
            induction xs generalizing k with
            | nil => cases hk
            | cons x xs' ih =>
              have hx4 : x.length = 4 := hall x (List.mem_cons_self ..)
              cases k with
              | zero =>
                rcases x with _ | ⟨b, bs⟩
                · cases hx4
                · simp
              | succ k' =>
                simp only [List.flatten_cons]
                have h4 : 4 * (k' + 1) = 4 + 4 * k' := by omega
                have hlt' : 4 * k' < xs'.flatten.length := by
                  simp only [List.flatten_cons, List.length_append, hx4] at hlt; omega
                have hge : x.length ≤ 4 * (k' + 1) := by omega
                rw [List.getElem_append_right hge]
                simp only [hx4, h4, Nat.add_sub_cancel_left]
                exact ih k' (fun p hp => hall p (List.mem_cons_of_mem _ hp))
                  (Nat.lt_of_succ_lt_succ hk) hlt'
          have hall4 : ∀ p ∈ pcs_mid, p.length = 4 := by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
            exact (hmid_each i (hmid_len ▸ hi)).1
          have hfl_j := htake_drop j pcs_mid hall4 (hmid_len ▸ hj32) (by rw [hflat_mid_len]; omega)
          have hhd_eq := hfl_j.trans hhd_j
          have hsub32 : coins0Bytes.drop 32 = pcs_mid.flatten ++ p33 := by
            have := congrArg (List.drop 32) hcoins_eq.symm
            rwa [List.drop_left' hp0_len] at this
          have heq_opt : coins0Bytes[32 + 4 * j]? = some ((gamma interp S g ent)[j]'h1) := by
            rw [← List.getElem?_drop, hsub32,
                List.getElem?_append_left (by rw [hflat_mid_len]; omega),
                List.getElem?_eq_getElem (by rw [hflat_mid_len]; omega)]
            exact hhd_eq
          have hc_lt : 32 + 4 * j < coins0Bytes.length := by rw [coins_slice_props.1]; omega
          rw [List.getElem?_eq_getElem hc_lt] at heq_opt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
          exact (Option.some.inj heq_opt).symm
        exact ⟨hp0_eq.symm.trans hp0_val, hent_val⟩
    · cases hf_end with | cons _ h2 => cases h2

private theorem hmacSha256Fast_len32 (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hmacSha256Fast
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq]
  exact sha256With_length sha256CompressFast _

private theorem gamma_computeMac_len8 {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp)
    (mk ikS ikR w : Bytes) :
    (gamma interp S g (computeMac mk ikS ikR w)).length = 8 := by
  unfold computeMac
  rw [gamma_trunc8, gamma_hmac_real S g hReal, List.length_take, hmacSha256Fast_len32]
  decide

private theorem messageDecrypt_inv_gen
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {me : Participant} {stH msgH pqH : Nat} {idx : UInt32}
    {ev : RunEvent} {vis : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches interp r S g tr (Step.messageDecrypt me stH msgH pqH idx) ev vis initIds) :
    ∃ st raw msg,
      me = ev.party ∧
      tr.at? stH = some (StT me st) ∧
      tr.at? msgH = some (NetE raw) ∧
      parseTrSignalMsg raw = some msg ∧
      ReadsFaithfully interp r S g tr
        ⟨.recv, [raw], if runWrapped ev then .preKeyInner (sessionBaseKeys tr stH) else .whisper, none⟩
        ev.input ∧
      ((∃ c seed c' pq,
          findRecvChain st.recv msg.ratchetKey = some c ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire) ∨
       (∃ st' c seed c' pq,
          findRecvChain st.recv msg.ratchetKey = none ∧
          ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c) ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)) := by
  obtain ⟨_, hparty, _, _, hok, _, hv_eq, inp, drs, outs, hv_split, _, _, _, hrf, _⟩ := hrm
  have hme : me = ev.party := Option.some.inj hparty
  have hok' : ((DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqH idx).run tr).1.isSome = true := by
    dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
  obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hrun
  obtain ⟨st, tr₁, hst, htr₁, hr1, _⟩ := bind_some_inv hrun
  obtain ⟨hat_st, htr₁'⟩ := getLocalState_tr_some_inv hst; rw [htr₁'] at htr₁; subst tr₁
  obtain ⟨msg, tr₂, hmsg, htr₂, hr2, _⟩ := bind_some_inv hr1
  obtain ⟨raw, hat_msg, hparse, _, htr₂'⟩ := receiveSignalMsg_some_inv hmsg; rw [htr₂'] at htr₂; subst tr₂
  dsimp only [stepView] at hv_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
  dsimp only [decVis] at hv_eq
  rw [getMessageSentAt_of_at?_net hat_msg] at hv_eq
  dsimp only [Option.map, Option.toList] at hv_eq
  simp only [List.cons_append] at hv_eq
  have hinp_eq : inp = ⟨.recv, [raw],
      if runWrapped ev then .preKeyInner (sessionBaseKeys tr stH) else .whisper, none⟩ :=
    (List.cons.inj (hv_split.symm.trans hv_eq)).1
  subst hinp_eq
  obtain ⟨⟨st', c, _⟩, _, herc, _, hr3, _⟩ := bind_some_inv hr2
  dsimp only at hr3
  rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> rw [hcons] at hr3
  · simp [Traceful.run_failure] at hr3
  · dsimp only at hr3
    rcases hrecv : DY.Spqr.spqrRecv st'.spqr msg.pqRatchet idx with _ | ⟨spqr', key⟩ <;> rw [hrecv] at hr3
    · simp [Traceful.run_failure] at hr3
    · dsimp only at hr3
      obtain ⟨_, _, _, _, hr4, _⟩ := bind_some_inv hr3
      obtain ⟨pq, _, _, _, hr5, _⟩ := bind_some_inv hr4
      obtain ⟨_, _, hvmd, _, _, _⟩ := bind_some_inv hr5
      unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
      obtain ⟨_, _, hgd_mac, _, _, _⟩ := bind_some_inv hvmd
      have hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire :=
        guard_some_inv hgd_mac
      refine ⟨st, raw, msg, hme, hat_st, hat_msg, hparse, hrf, ?_⟩
      rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
      unfold recvChainFor at herc
      rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0 <;> rw [hfind] at herc
      · dsimp only at herc
        by_cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey
        · rw [if_pos' hlo] at herc; simp [Traceful.run_failure] at herc
        · have hlo_f : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false := by
            cases hx : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> simp [hx] at hlo ⊢
          have herc_rat := (Runs.ensureReceiverChain_ratchet (tr := tr) hfind hlo_f).1
          rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc_rat
          unfold recvChainFor at herc_rat
          rw [hfind] at herc_rat; dsimp only at herc_rat
          have hpair := Option.some.inj (herc.symm.trans herc_rat)
          have hrs_eq : ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c) := by
            injection hpair with hst' hp2
            injection hp2 with hc _
            exact Prod.ext hst'.symm hc.symm
          exact Or.inr ⟨st', c, seed, c', pq, rfl, hrs_eq, hcons, hmac⟩
      · dsimp only at herc
        rw [Traceful.run_pure] at herc
        injection herc with hpair
        injection hpair with hst' hp2
        injection hp2 with hc _
        subst hst'; subst hc
        exact Or.inl ⟨c0, seed, c', pq, rfl, hcons, hmac⟩

private theorem not_pubMac_seed_of_consume {W : Bytes → Prop} {L : Nat → Prop}
    {c : RecvChain} {cnt : UInt32} {seed : Bytes} {c' : RecvChain}
    (hc : ¬ PubMac W L c.chainKey)
    (hcons : consumeMessageKey c cnt = some (seed, c')) :
    ¬ PubMac W L seed := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hpair
  have hseed : seed = (kdfCk (chainKeyAt c.chainKey (cnt.toNat - c.index.toNat))).2 :=
    (Prod.mk.inj hpair.symm).1
  rw [hseed]
  exact PubMac.not_kdfCk_snd (PubMac.not_chainKeyAt hc _)

private theorem pubMac_mac_of_parseTrSignalMsg {W : Bytes → Prop} {L : Nat → Prop}
    {raw : Bytes} {msg : TRSignalMsg}
    (hraw : PubMac W L raw) (hparse : parseTrSignalMsg raw = some msg) :
    PubMac W L msg.mac := by
  unfold parseTrSignalMsg at hparse
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hparse
  rcases hsp : Concat.split raw (raw.length - Trunc.trunc8Length) with _ | ⟨w, mc⟩ <;>
    rw [hsp] at hparse
  · cases hparse
  · dsimp only at hparse
    rcases hfw : TrWire.trWireMsgFields? w with _ | x <;> rw [hfw] at hparse
    · cases hparse
    · injection hparse with hm_eq
      subst hm_eq
      dsimp only
      have hcat : raw = Concat.concat w mc :=
        (Concat.concat_split raw (raw.length - Trunc.trunc8Length) w mc hsp).symm
      rw [hcat] at hraw
      exact (PubMac.inv_cat hraw).2

/-! ## 4. Main Refutation Theorem (`not_explains_real`) -/

private theorem stT_state_inj {p₁ p₂ : Participant} {s₁ s₂ : TRState}
    (h : StT p₁ s₁ = StT p₂ s₂) : s₁ = s₂ := by
  dsimp only [StT] at h
  injection h with hls
  exact (PersistentLocalState.LocalState.mk.inj hls).2

theorem not_explains_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r) :
    ¬ Explains iw.1 r S g ss vis m2Events := by
  intro hex
  let interp := iw.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hb : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  have hregA : r.regIdA = 1111 := hFits.1.1.2.2.1
  have hs0 : r.ikASecBytes = setup.aliceId := hFits.1.1.2.2.2.2.2.2.1
  have hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob" := setupTrace_eq_b1 ha hb hopk
  obtain ⟨_hgs, hgwf, ⟨_, _, hswf, _⟩, hm⟩ := hex
  -- Unpack Step 0 (`ev0`)
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hinv₀, hrm₀, hm₁⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev0.exit = some (0, out0Raw)) hm
  obtain ⟨hgwf₀, hgwf_rest₁⟩ := ghostWF_append hgwf
  obtain ⟨hswf_pre₀, _, _, hswf₁⟩ := (stepsWF_append pre₀ (s₀ :: ss₁) (setupTrace r)).mp hswf
  set tr₀ := runSteps pre₀ (setupTrace r)
  let W : Bytes → Prop := fun w =>
    gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes
  let L : Nat → Prop := fun t => t ≠ 5 ∧ t ≠ tr₀.length
  obtain ⟨hnet₀, hlen₀⟩ := netPubMac_and_len_runSteps_invisible hinv₀ hswf_pre₀
    (hst_b1 ▸ netPubMac_setupTr4 W L)
  have hlen_setup : (setupTrace r).length = 22 := by rw [hst_b1, setupTr4_length]
  have htr₀_ge22 : 22 ≤ tr₀.length := hlen_setup ▸ hlen₀
  -- Invert `s₀` on `ev0`
  have hs₀_inv : ∃ spkPk pqPk,
      s₀.next tr₀ = aliceTr tr₀ "alice" "bob" (randTerm 0 32)
        (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk ∧
      gamma interp S g (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ek =
        compPubOfIdx 3 ∧
      gamma interp S g (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ct =
        kyberCt0Bytes := by
    obtain ⟨_, hparty, hfits, hpeer, hok, _, hv_eq, inp, drs, outs, hv_split,
      hinp, hdrs, houts, _, _⟩ := hrm₀
    cases s₀ with
    | aliceStart a b idH regB bh =>
      have ha' : a = "alice" := Option.some.inj hparty; subst ha'
      dsimp only [Step.MatchesSetupPeer] at hpeer; rw [hb] at hpeer; subst hpeer
      have hok' : ((DY.Libsignal.Composed.aliceStart "alice" "bob" idH regB bh).run tr₀).1.isSome = true := by
        dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
      obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
        only [DY.Libsignal.Composed.aliceStart_eq_inline] at hrun
      obtain ⟨_, _, hhs, _, _⟩ := bind_some_inv hrun
      unfold DY.Libsignal.PQXDH.aliceHandshake at hhs
      obtain ⟨ikA, _, hik, htr_ik, hhs1, _⟩ := bind_some_inv hhs
      obtain ⟨hat_ik, htr_ik'⟩ := getKey_some_inv hik; rw [htr_ik'] at htr_ik; subst htr_ik
      obtain ⟨⟨ikBPk, vkB⟩, _, hreg, htr_reg, hhs2, _⟩ := bind_some_inv hhs1
      obtain ⟨honB, hat_reg, htr_reg'⟩ := lookupIdentity_some_inv hreg; rw [htr_reg'] at htr_reg; subst htr_reg
      obtain ⟨spkPk, _, hspk, htr_spk, hhs3, _⟩ := bind_some_inv hhs2
      obtain ⟨hat_spk, htr_spk'⟩ := receiveMessage_some_inv hspk; rw [htr_spk'] at htr_spk; subst htr_spk
      obtain ⟨spkSig, _, hss, htr_ss, hhs4, _⟩ := bind_some_inv hhs3
      obtain ⟨hat_ss, htr_ss'⟩ := receiveMessage_some_inv hss; rw [htr_ss'] at htr_ss; subst htr_ss
      obtain ⟨pqPk, _, hpq, htr_pq, hhs5, _⟩ := bind_some_inv hhs4
      obtain ⟨hat_pq, htr_pq'⟩ := receiveMessage_some_inv hpq; rw [htr_pq'] at htr_pq; subst htr_pq
      obtain ⟨pqSig, _, hps, htr_ps, hhs6, _⟩ := bind_some_inv hhs5
      obtain ⟨hat_ps', htr_ps''⟩ := receiveMessage_some_inv hps; rw [htr_ps''] at htr_ps; subst htr_ps
      obtain ⟨_, _, hgd1, htr_g1, hhs7, _⟩ := bind_some_inv hhs6
      have hv1 : Signature.verify vkB (DY.Libsignal.PQXDH.encodeEC spkPk) spkSig = true := guard_some_inv hgd1
      rw [_root_.guard, if_pos' hv1, Traceful.run_pure] at htr_g1; subst htr_g1
      obtain ⟨_, _, hgd2, htr_g2, hhs8, _⟩ := bind_some_inv hhs7
      have hv2 : Signature.verify vkB (DY.Libsignal.PQXDH.encodeKEM pqPk) pqSig = true := guard_some_inv hgd2
      rw [_root_.guard, if_pos' hv2, Traceful.run_pure] at htr_g2; subst htr_g2
      have hikA_eq : ikA = randTerm 0 32 := by
        dsimp only [tr₀] at hat_ik
        rw [runSteps_invisible_at?_pqxdhState hinv₀, hst_b1, setupTr4_pqxdhState_eq] at hat_ik
        split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik)))
        all_goals simp [StP] at hat_ik
        exact hat_ik.symm
      subst hikA_eq
      have hikB_eq : ikBPk = DiffieHellman.dhPk (randTerm 5 32) := by
        dsimp only [tr₀] at hat_reg
        have hat_ev : (tr₀.getEventAt PQXDHEvent regB) =
            some (.IdentityRegistered "bob" ikBPk vkB honB) := by
          rw [DY.Trace.getEventAt_eq_1, hat_reg]
        rw [runSteps_invisible_getEventAt_pqxdh hinv₀, hst_b1,
            DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq] at hat_ev
        by_cases h18 : regB = 18 <;> simp [h18, EvP] at hat_ev
        by_cases h12 : regB = 12 <;> simp [h12, EvP] at hat_ev
        by_cases h6 : regB = 6 <;> simp [h6, EvP] at hat_ev
        · exact hat_ev.1.symm
        · by_cases h1 : regB = 1 <;> simp [h1, EvP] at hat_ev
      subst hikB_eq
      have hopk_none : bh.opk = none := by
        cases hopk_bh : bh.opk with
        | none => rfl
        | some oi =>
          rw [hopk_bh] at hhs8; dsimp only at hhs8
          obtain ⟨opkPk, _, hopk_m, _, _, _⟩ := bind_some_inv hhs8
          obtain ⟨hat_opk, _⟩ := receiveMessage_some_inv hopk_m
          dsimp only [tr₀] at *
          dsimp only [stepView] at hv_eq
          rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
          dsimp only [aliceVis] at hv_eq; rw [List.cons_append] at hv_eq
          have hinp_eq : inp = ⟨.recv, received (runSteps pre₀ (setupTrace r))
              ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ :=
            (List.cons.inj (hv_split.symm.trans hv_eq)).1
          rw [hinp_eq, hopk_bh] at hinp
          simp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry, received, Option.toList,
            List.cons_append, List.nil_append, List.filterMap, tr₀] at hinp hat_spk hat_ss hat_pq hat_ps' hat_opk
          rw [getMessageSentAt_of_at?_net hat_spk, getMessageSentAt_of_at?_net hat_ss,
              getMessageSentAt_of_at?_net hat_pq, getMessageSentAt_of_at?_net hat_ps',
              getMessageSentAt_of_at?_net hat_opk] at hinp
          dsimp only [PreKeyBundleLayoutMatches, ev0] at hinp
          rw [bun0Raw_eq] at hinp
          have hb4 : DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bun0Bytes = some 0#8 :=
            bun0_props.2.1
          rw [hinp.2.2.1] at hb4; cases hb4
      rw [hopk_none] at hhs8; dsimp only at hhs8
      obtain ⟨_, _, _, htr_p, hhs9, _⟩ := bind_some_inv hhs8
      rw [Traceful.run_pure] at htr_p; subst htr_p
      obtain ⟨_, _, _, htr_ek, hhs10, _⟩ := bind_some_inv hhs9
      rw [(Runs.genRand tr₀ 32).2] at htr_ek; subst htr_ek
      obtain ⟨_, _, hgd_lo, _, _, _⟩ := bind_some_inv hhs10
      have hlow_b : (!DY.Libsignal.PQXDH.x25519LowOrder spkPk) = true := guard_some_inv hgd_lo
      have hlow : DY.Libsignal.PQXDH.x25519LowOrder spkPk = false := by
        cases hx : DY.Libsignal.PQXDH.x25519LowOrder spkPk <;> simp [hx] at hlow_b ⊢
      have hruns0 := Runs.aliceStart hat_ik hat_reg hat_spk hat_ss hat_pq hat_ps' hv1 hv2 hopk_none hlow
      have hnext0 : (Step.aliceStart "alice" "bob" idH regB bh).next tr₀ =
          aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk := by
        dsimp only [Step.next, Step.toInput]; erw [stepIn_next]; exact hruns0.2
      -- Pin `γ pqPk = setup.kyberPk` and `γ ek0, γ ent0` from `stepView`
      have hexp0 : DY.Libsignal.Composed.Refinement.exposures tr₀
          (aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk) = [] := by
        unfold DY.Libsignal.Composed.Refinement.exposures DY.Libsignal.Composed.Refinement.newIndices
        have hlen_tr : (aliceTr tr₀ "alice" "bob" (randTerm 0 32)
            (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).length = tr₀.length + 9 := by
          simp only [aliceTr, aliceTrOpt, length_append_eq, Nat.add_assoc]
        rw [hlen_tr, Nat.add_sub_cancel_left]
        have hpq_nil : (List.range' tr₀.length 9).filterMap
            (DY.Libsignal.Composed.Refinement.pqExposureAt
              (aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk)) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro j hj; rw [List.mem_range'_1] at hj
          unfold DY.Libsignal.Composed.Refinement.pqExposureAt
          rw [DY.Trace.getEventAt_eq_1, aliceTr_pqxdhEvent_eq]
          by_cases h5 : j = tr₀.length + 5
          · rw [if_pos' h5]
          · rw [if_neg' h5, at?_ge_length_eq tr₀ hj.1]
        have htr_nil : (List.range' tr₀.length 9).filterMap
            (DY.Libsignal.Composed.Refinement.trExposureAt
              (aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk)) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro j hj; rw [List.mem_range'_1] at hj
          unfold DY.Libsignal.Composed.Refinement.trExposureAt
          rw [DY.Trace.getEventAt_eq_1]
          dsimp only [aliceTr, aliceTrOpt]
          repeat first
            | rw [at?_append_other_eq (E₂ := ProtocolEvent.ExecEntryT TREvent) rfl]
            | rw [at?_append_same_eq (fun _ => rfl)]
          simp only [length_append_eq, Nat.add_assoc, Nat.reduceAdd]
          by_cases h6 : j = tr₀.length + 6
          · subst h6; simp [EvT]
          · rw [if_neg' h6, at?_ge_length_eq tr₀ hj.1]
        rw [hpq_nil, htr_nil]; rfl
      have hnr0 : (DY.Libsignal.Composed.Refinement.newRandoms tr₀
          (aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk)).map (·.1) =
          [randTerm tr₀.length 32, randTerm (tr₀.length + 1) 32, randTerm (tr₀.length + 2) 32] := by
        unfold DY.Libsignal.Composed.Refinement.newRandoms DY.Libsignal.Composed.Refinement.newIndices
        have hlen_tr : (aliceTr tr₀ "alice" "bob" (randTerm 0 32)
            (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).length = tr₀.length + 9 := by
          simp only [aliceTr, aliceTrOpt, length_append_eq, Nat.add_assoc]
        rw [hlen_tr, Nat.add_sub_cancel_left]
        have hr9 : List.range' tr₀.length 9 =
            [tr₀.length, tr₀.length + 1, tr₀.length + 2, tr₀.length + 3, tr₀.length + 4,
             tr₀.length + 5, tr₀.length + 6, tr₀.length + 7, tr₀.length + 8] := by rfl
        rw [hr9]
        dsimp only [List.filterMap, aliceTr, aliceTrOpt]
        repeat first
          | rw [at?_append_other_eq (E₂ := Random.ExecEntryT) rfl]
          | rw [at?_append_same_eq (fun _ => rfl)]
        simp only [length_append_eq, Nat.add_assoc, Nat.reduceAdd, ↓reduceIte]
        have h10 : tr₀.length + 1 ≠ tr₀.length := by omega
        have h21 : tr₀.length + 2 ≠ tr₀.length + 1 := by omega
        have h20 : tr₀.length + 2 ≠ tr₀.length := by omega
        simp only [if_neg' h10, if_neg' h21, if_neg' h20,
          if_neg' (by omega : tr₀.length ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 1 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 3 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 3 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 3 ≠ tr₀.length),
          if_neg' (by omega : tr₀.length + 4 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 4 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 4 ≠ tr₀.length),
          if_neg' (by omega : tr₀.length + 5 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 5 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 5 ≠ tr₀.length),
          if_neg' (by omega : tr₀.length + 6 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 6 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 6 ≠ tr₀.length),
          if_neg' (by omega : tr₀.length + 7 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 7 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 7 ≠ tr₀.length),
          if_neg' (by omega : tr₀.length + 8 ≠ tr₀.length + 2),
          if_neg' (by omega : tr₀.length + 8 ≠ tr₀.length + 1),
          if_neg' (by omega : tr₀.length + 8 ≠ tr₀.length),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 3),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 4),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 5),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 6),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 7),
          at?_ge_length_eq tr₀ (by omega : tr₀.length ≤ tr₀.length + 8)]
        rfl
      dsimp only [stepView] at hv_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hnext0, hexp0, List.append_nil] at hv_eq
      dsimp only [aliceVis] at hv_eq
      rw [hopk_none, Option.toList, List.append_nil, hnr0] at hv_eq
      have hrec0 : received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] =
          [spkPk, spkSig, pqPk, pqSig] := by
        simp only [received, List.filterMap,
          getMessageSentAt_of_at?_net hat_spk, getMessageSentAt_of_at?_net hat_ss,
          getMessageSentAt_of_at?_net hat_pq, getMessageSentAt_of_at?_net hat_ps']
      rw [hrec0] at hv_eq
      have houts0_nil : outs = [] := by
        unfold OutputsMatch at houts; dsimp only [ev0] at houts; exact houts
      subst houts0_nil; rw [List.append_nil] at hv_split
      have hinp0_eq := (List.cons.inj (hv_split.symm.trans hv_eq)).1
      have hdrs0_eq := (List.cons.inj (hv_split.symm.trans hv_eq)).2
      subst hinp0_eq; subst hdrs0_eq
      dsimp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry, PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch, ev0] at hinp
      rw [bun0Raw_eq] at hinp
      have hg_pqpk : gamma interp S g pqPk = setup.kyberPk :=
        kyberKey_inj (hinp.2.1.2.2.2.1.symm.trans bun0_props.2.2.2.2.2.1)
      dsimp only [ev0] at hdrs; rw [coins0Raw_eq] at hdrs
      obtain ⟨hg_ek0, hg_ent0⟩ := drawsMatch_aliceDraws_ek_ent hgwf₀
        (fun v hv => by rw [hv_eq]; exact List.mem_cons_of_mem _ hv) hdrs
      have h_crnd : ∀ t n,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd t n = randTerm t n :=
        fun _ _ => rfl
      have hg_ek_pk : gamma interp S g
          (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ek =
          compPubOfIdx 3 := by
        dsimp only [aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
        rw [h_crnd, gamma_dhPk_real S g hReal (by rw [hg_ek0]; exact coins_slice_props.2.2.2.2.2.2.2.2.1),
            hg_ek0]
        exact x25519_pub_facts.2.2.2.1
      have hg_ct_pk : gamma interp S g
          (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ct =
          kyberCt0Bytes := by
        dsimp only [aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          DY.Libsignal.PQXDH.aliceAgreement]
        unfold gamma
        rw [gamma'_kemEncap_fst_real S g hReal
          (by rw [hg_pqpk]; exact kyber_lengths_7003.1)
          (by rw [h_crnd, hg_ent0]; exact kyber_lengths_7003.2.2.1)
          (by rw [hg_pqpk, h_crnd, hg_ent0]; exact kyber_encaps_7003)]
        rfl
      exact ⟨spkPk, pqPk, hnext0, hg_ek_pk, hg_ct_pk⟩
    | _ => simp [Step.FitsCmd, ev0] at hfits
  obtain ⟨spkPk, pqPk, hnext₀, hg_ek_pk, hg_ct_pk⟩ := hs₀_inv
  set o₀ := aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  set stA₀ := aliceSt "bob" o₀ (rnd (tr₀.length + 2) 32)
  set trA₀ := aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  rw [hnext₀] at hswf₁ hm₁
  -- Key secrecy of `stA₀` outside `PubMac W L`
  have hnot_ikm₀ : ¬ PubMac W L (pqxdhIkm (agree spkPk (randTerm 0 32))
      (agree (DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₀.length 32))
      (agree spkPk (randTerm tr₀.length 32)) none
      (PQKem.kemEncap pqPk (randTerm (tr₀.length + 1) 32)).2) := by
    refine PubMac.not_pqxdhIkm (PubMac.not_agree ?_ ?_)
    · exact PubMac.not_rand (fun h => h.2 rfl)
    · exact PubMac.not_rand (fun h => h.1 rfl)
  have hstA₀_sec : ¬ PubMac W L stA₀.rk ∧ ∀ c ∈ stA₀.recv, ¬ PubMac W L c.chainKey := by
    dsimp only [stA₀, aliceSt, DY.Libsignal.TripleRatchet.initAliceState,
      o₀, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement, Option.map]
    have h_crnd : ∀ t n,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd t n = randTerm t n :=
      fun _ _ => rfl
    simp only [h_crnd]
    refine ⟨PubMac.not_createChain_fst _ _ (PubMac.not_pqxdhKdf_rk hnot_ikm₀), ?_⟩
    intro c hc
    rcases List.mem_singleton.mp hc with rfl
    exact PubMac.not_pqxdhKdf_ck hnot_ikm₀
  have hnet_trA₀ : NetPubMac W L trA₀ := netPubMac_aliceTr hnet₀
  have hno_trA₀ : NoSkippedKeys trA₀ :=
    noSkippedKeys_aliceTr (noSkippedKeys_runSteps_invisible hinv₀ (hst_b1 ▸ noSkippedKeys_setupTr4))
  have hlen_trA₀ : trA₀.length = tr₀.length + 9 := by
    simp only [trA₀, aliceTr, aliceTrOpt, length_append_eq, Nat.add_assoc]
  -- Unpack Step 1 (`ev1_m2`)
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hinv₁, hrm₁, hm₂⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev1_m2.exit = some (0, out1M2Raw)) hm₁
  obtain ⟨_, hgwf_rest₂⟩ := ghostWF_append hgwf_rest₁
  obtain ⟨hswf_pre₁, _, hs₁_lok, hswf₂⟩ := (stepsWF_append pre₁ (s₁ :: ss₂) trA₀).mp hswf₁
  set tr₁ := runSteps pre₁ trA₀
  obtain ⟨hnet₁, hlen₁⟩ := netPubMac_and_len_runSteps_invisible hinv₁ hswf_pre₁ hnet_trA₀
  obtain ⟨stH₁, cl₁, pqH₁, w₁_sent, hs₁_eq, hls₁, _, _⟩ :=
    runMatches_filter_send_send (rfl : ev1_m2.cmd = .send peerAddrBob) hrm₁
  dsimp only [ev1_m2] at hs₁_eq; subst hs₁_eq
  obtain ⟨st₁, hat_st₁, rfl, hnext₁, hls₁', hexp₁, hedr₁⟩ :=
    messageEncrypt_pin_aux hs₁_lok hrm₁.2.2.2.2.1
  have hst₁_pin : stH₁ = tr₀.length + 8 ∧ st₁ = stA₀ := by
    dsimp only [tr₁] at hat_st₁
    rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat_st₁
    split at hat_st₁
    · rename_i hidx
      injection hat_st₁ with hst_eq
      exact ⟨hidx, (stT_state_inj hst_eq).symm⟩
    · rw [runSteps_invisible_at?_trState hinv₀, hst_b1, setupTr4_trState_none] at hat_st₁
      cases hat_st₁
  obtain ⟨rfl, rfl⟩ := hst₁_pin
  -- Pin `γ wire₁ = wire1M2Bytes` from `OutputsMatch` on `ev1_m2`
  have hw₁_sent_eq : w₁_sent = encMsg stA₀ (randTerm (tr₁.length + 1) cl₁)
      (Spqr.spqrSend stA₀.spqr (randTerm (tr₁.length + 1) cl₁)).2.1
      (randTerm tr₁.length 32) := Option.some.inj (hls₁.symm.trans hls₁')
  subst hw₁_sent_eq
  have hwrap₁ : runWrapped ev1_m2 = true := by
    dsimp only [runWrapped, ev1_m2]; rw [out1M2Raw_eq]; decide +kernel
  obtain ⟨_, _, _, _, hok₁, _, hv₁_eq, inp₁, drs₁, outs₁, hv₁_split, _, _, houts₁, _, _⟩ := hrm₁
  dsimp only [stepView] at hv₁_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok₁ h), hexp₁, List.append_nil,
      hwrap₁, hedr₁] at hv₁_eq
  -- `pendingPreKey tr₁ (tr₀.length + 8)` must be `some (o₀.ek, o₀.ct)`
  have hppk₁ : pendingPreKey tr₁ (tr₀.length + 8) = some (o₀.ek, o₀.ct) := by
    cases hpp : pendingPreKey tr₁ (tr₀.length + 8) with
    | none =>
      unfold encSendEntry at hv₁_eq
      rw [hls₁', hpp, List.append_nil] at hv₁_eq
      unfold OutputsMatch at houts₁
      dsimp only [ev1_m2] at houts₁
      obtain ⟨vo, rfl, hvo_bm⟩ := houts₁
      have hkind_send : vo.kind = .send := hvo_bm.1.symm
      have hmem_vo : vo ∈ inp₁ :: (drs₁ ++ [vo]) := by simp
      rw [hv₁_split.symm.trans hv₁_eq] at hmem_vo
      by_cases hcl0 : cl₁ = 0 <;> simp [hcl0, rngEntry] at hmem_vo
      · subst hmem_vo; cases hkind_send
      · rcases hmem_vo with rfl | rfl <;> cases hkind_send
    | some pair =>
      rcases pair with ⟨ek_p, ct_p⟩
      unfold pendingPreKey at hpp
      have hat_ls : tr₁.getLocalStateAt TRState (tr₀.length + 8) = some ⟨"alice", stA₀⟩ := by
        unfold DY.ExecTrace.getLocalStateAt
        dsimp only [tr₁]
        rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq, if_pos' rfl]; rfl
      rw [hat_ls] at hpp; dsimp only at hpp
      split at hpp; · cases hpp
      obtain ⟨ev_p, hmem_ev, hfind_p⟩ := List.exists_of_findSome?_eq_some hpp
      unfold sessionHandshakeEvents at hmem_ev
      obtain ⟨idx_hs, _, hget_hs⟩ := List.mem_filterMap.mp hmem_ev
      cases hc_ev : tr₁.getEventAt ComposedEvent idx_hs <;> rw [hc_ev] at hget_hs
      · cases hget_hs
      · rename_i cev
        cases cev with
        | HandshakeSession s_hs d_hs =>
          dsimp only at hget_hs
          split at hget_hs; swap; · cases hget_hs
          dsimp only [tr₁] at hc_ev hget_hs
          rw [runSteps_invisible_getEventAt_comp hinv₁,
              DY.Trace.getEventAt_eq_1, aliceTr_compEvent_eq] at hc_ev
          by_cases h7 : idx_hs = tr₀.length + 7
          · rw [if_pos' h7] at hc_ev
            dsimp only [EvC] at hc_ev
            have hd_eq : d_hs = tr₀.length + 5 :=
              (congrArg (fun x : Option ComposedEvent =>
                match x with | some (.HandshakeSession _ d) => d | _ => 0) hc_ev).symm
            subst hd_eq
            rw [runSteps_invisible_getEventAt_pqxdh hinv₁,
                DY.Trace.getEventAt_eq_1,
                aliceTr_pqxdhEvent_eq, if_pos' rfl] at hget_hs
            dsimp only [EvP] at hget_hs
            have hev_eq := Option.some.inj hget_hs.symm
            rw [hev_eq] at hfind_p
            exact hfind_p.symm
          · rw [if_neg' h7] at hc_ev
            dsimp only [tr₀] at hc_ev
            rw [runSteps_invisible_at?_nonNet (E := ProtocolEvent.ExecEntryT ComposedEvent)
                (fun _ => rfl) hinv₀, hst_b1, setupTr4_compEvent_none] at hc_ev
            cases hc_ev
  have hese₁ : encSendEntry tr₁ ((Step.messageEncrypt "alice" (tr₀.length + 8) cl₁ (tr₁.length + 2)).next tr₁)
      (tr₀.length + 8) true =
      [⟨.send, [o₀.ek, o₀.ct, encMsg stA₀ (randTerm (tr₁.length + 1) cl₁)
        (Spqr.spqrSend stA₀.spqr (randTerm (tr₁.length + 1) cl₁)).2.1
        (randTerm tr₁.length 32)], .preKeySend, none⟩] := by
    unfold encSendEntry; rw [hls₁', hppk₁]
  rw [hese₁, List.cons_append] at hv₁_eq
  have hinp₁_eq : inp₁ = ⟨.pt, [randTerm tr₁.length 32], .single, none⟩ :=
    (List.cons.inj (hv₁_split.symm.trans hv₁_eq)).1
  subst hinp₁_eq
  have houts₁_k : ∃ v, outs₁ = [v] ∧ v.kind = .send := by
    unfold OutputsMatch at houts₁; dsimp only [ev1_m2] at houts₁
    obtain ⟨vo, rfl, hvo⟩ := houts₁; exact ⟨vo, rfl, hvo.1.symm⟩
  obtain ⟨_, houts₁_eq⟩ := drs_outs_of_stepView_send houts₁_k (hv₁_split.symm.trans hv₁_eq)
  unfold OutputsMatch at houts₁
  dsimp only [ev1_m2] at houts₁
  rw [houts₁_eq] at houts₁
  obtain ⟨vo₁, hvo₁_eq, hbm_out₁⟩ := houts₁
  have hvo₁ := List.singleton_injective hvo₁_eq.symm
  subst hvo₁
  dsimp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry, SendMatches] at hbm_out₁
  obtain ⟨pkId, spkId, kpkId, hids, hwire₁_eq⟩ := hbm_out₁.2
  have hinitIds₁ : DY.Libsignal.Composed.Refinement.nextBundleIds none ev0 = some (none, 7#32, 9#32) := by
    unfold DY.Libsignal.Composed.Refinement.nextBundleIds
    dsimp only [ev0]; rw [bun0Raw_eq]; exact congrArg some bun0_props.2.2.1
  rw [hinitIds₁] at hids
  injection hids with hids'
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ hids'
  have hpub_ikA : pubBytes interp r.ikASecBytes = compPubOfIdx 0 := by
    unfold pubBytes
    rw [hs0, interp_x25519Pub_real hReal coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1,
        x25519_pub_facts.1]
  rw [out1M2Raw_eq, hregA, hpub_ikA, hg_ek_pk, hg_ct_pk] at hwire₁_eq
  set m₁ := randTerm tr₁.length 32
  set c₁ := randTerm (tr₁.length + 1) cl₁
  set pq₁ := (Spqr.spqrSend stA₀.spqr c₁).2.1
  set w₁ := encMsg stA₀ c₁ pq₁ m₁
  have hg_w₁ : gamma interp S g w₁ = msg1M2Bytes :=
    preKeyWire_msg_inj_7003 (by decide : msg1M2Bytes.length = 159)
      (hwire₁_eq.symm.trans out1M2_preKeyWire_eq)
  set keys₁ := trMsgKeys pq₁ (kdfCk stA₀.cks).2
  set wire₁ := DY.Libsignal.TripleRatchet.trHonestWireMsg (DiffieHellman.dhPk stA₀.dhs) stA₀.ns stA₀.pn
    (SymEnc.symEnc keys₁.cipherKey keys₁.iv m₁) (Spqr.spqrSend stA₀.spqr c₁).2.2
  set mac₁ := computeMac keys₁.macKey stA₀.myIk stA₀.peerIk wire₁
  have hmsg1_split : msg1M2Bytes = wire1M2Bytes ++ mac1M2Bytes := by decide +kernel
  have hsplit_w₁ : gamma interp S g wire₁ ++ gamma interp S g mac₁ = wire1M2Bytes ++ mac1M2Bytes := by
    simpa [w₁, encMsg, gamma_concat] using hg_w₁.trans hmsg1_split
  have hg_wire₁ : gamma interp S g wire₁ = wire1M2Bytes :=
    (append_inj_of_right_len (gamma_computeMac_len8 S g hReal _ _ _ _)
      (by decide : mac1M2Bytes.length = 8) hsplit_w₁).1
  set trE₁ := encTrCl tr₁ "alice" (tr₀.length + 8) stA₀ cl₁
  rw [hnext₁] at hswf₂ hm₂
  have hL_tr₁ : L tr₁.length := by
    refine ⟨?_, ?_⟩ <;> (dsimp only [tr₁, tr₀] at hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega)
  have hnet_trE₁ : NetPubMac W L trE₁ := netPubMac_encTrCl hnet₁ hL_tr₁ (Or.inl hg_wire₁)
  have hno_trE₁ : NoSkippedKeys trE₁ :=
    noSkippedKeys_encTrCl (noSkippedKeys_runSteps_invisible hinv₁ hno_trA₀)
  have hlen_trE₁ : trE₁.length = tr₁.length + 7 := by
    simp only [trE₁, encTrCl, length_append_eq, Nat.add_assoc]
  have halice_trE₁ : ∀ i st, trE₁.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := by
    intro i st hat
    dsimp only [trE₁] at hat
    rw [encTrCl_trState_eq] at hat
    split at hat
    · injection hat with heq
      have hst_eq := stT_state_inj heq
      subst hst_eq; exact hstA₀_sec
    · rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat
      split at hat
      · injection hat with heq
        have hst_eq := stT_state_inj heq
        subst hst_eq; exact hstA₀_sec
      · rw [runSteps_invisible_at?_trState hinv₀, hst_b1, setupTr4_trState_none] at hat
        cases hat
  -- Unpack Step 2 (`ev2_m2`, `bobStart`)
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hinv₂, hrm₂, hm₃⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev2_m2.exit = some (0, pt1M2Raw)) hm₂
  obtain ⟨_, hgwf_rest₃⟩ := ghostWF_append hgwf_rest₂
  obtain ⟨hswf_pre₂, _, _, hswf₃⟩ := (stepsWF_append pre₂ (s₂ :: ss₃) trE₁).mp hswf₂
  set tr₂ := runSteps pre₂ trE₁
  obtain ⟨hnet₂, hlen₂⟩ := netPubMac_and_len_runSteps_invisible hinv₂ hswf_pre₂ hnet_trE₁
  have hbd₂ : bobDoneBaseKeys tr₂ = [] := by
    dsimp only [tr₂, trE₁, tr₁, trA₀, tr₀]
    rw [runSteps_invisible_bobDoneBaseKeys hinv₂, encTrCl_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₁, aliceTr_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₀, hst_b1, setupTr4_bobDone_nil]
  have hpqState₂ : ∀ i, (tr₂.at? i :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i := by
    intro i
    dsimp only [tr₂, trE₁, tr₁, trA₀, tr₀]
    rw [runSteps_invisible_at?_pqxdhState hinv₂, encTrCl_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₁, aliceTr_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₀, hst_b1]
  have hregA₂ : ∀ i ik vk hon,
      (tr₂.at? i : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) →
      ik = DiffieHellman.dhPk (randTerm 0 32) := by
    intro i ik vk hon hat
    dsimp only [tr₂, trE₁, tr₁, trA₀, tr₀] at hat
    rw [runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₂, encTrCl_pqxdhEvent_eq,
        runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₁, aliceTr_pqxdhEvent_eq] at hat
    split at hat
    · simp [EvP] at hat
    · rw [runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₀, hst_b1, setupTr4_pqxdhEvent_eq] at hat
      by_cases h18 : i = 18 <;> simp [h18, EvP] at hat
      by_cases h12 : i = 12 <;> simp [h12, EvP] at hat
      by_cases h6 : i = 6 <;> simp [h6, EvP] at hat
      by_cases h1 : i = 1 <;> simp [h1, EvP] at hat
      exact hat.1.symm
  have hs₂_inv : ∃ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ spqr'₂ idx₂,
      s₂.next tr₂ = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
      Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet idx₂ = some (spqr'₂, key₂) := by
    have hchk := checkPreKey7003_m2
    unfold Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs.checkPreKey7003 at hchk
    rcases hp_parse : parsePreKeyWire out1M2Bytes with _ | p <;> rw [hp_parse] at hchk
    · cases hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hp_cnt : p.inner.counter = 0 := hchk.1.1.1.1.2
      obtain ⟨_, hparty, hfits, hpeer, hok, _, hv_eq, inp, _, _, hv_split,
        _, _, _, hrf, hpf⟩ := hrm₂
      have hpf_p := hpf p (by dsimp only [ev2_m2]; rw [out1M2Raw_eq]; exact hp_parse)
      rw [hbd₂] at hpf_p
      cases s₂ with
      | messageDecrypt _ _ _ _ _ => simp at hpf_p
      | messageDecryptSkipped _ _ _ _ _ _ => simp at hpf_p
      | bobStart b a kh regA mh pqH spqrIdx =>
        have hb' : b = "bob" := Option.some.inj hparty; subst hb'
        dsimp only [Step.MatchesSetupPeer] at hpeer; rw [ha] at hpeer; subst hpeer
        have hok' : ((DY.Libsignal.Composed.bobStart "bob" "alice" kh regA mh pqH spqrIdx).run tr₂).1.isSome = true := by
          dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
        obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
        simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
          only [DY.Libsignal.Composed.bobStart_eq_inline] at hrun
        obtain ⟨o_hs, tr_hs, hhs, htr_hs, hr1, _⟩ := bind_some_inv hrun
        have hhs_orig := hhs
        unfold DY.Libsignal.PQXDH.bobHandshake at hhs
        obtain ⟨ikB, _, hik, htr_ik, hh1, _⟩ := bind_some_inv hhs
        obtain ⟨hat_ik, htr_ik'⟩ := getKey_some_inv hik; rw [htr_ik'] at htr_ik; subst htr_ik
        obtain ⟨spkSk, _, hspk, htr_spk, hh2, _⟩ := bind_some_inv hh1
        obtain ⟨hat_spk, htr_spk'⟩ := getKey_some_inv hspk; rw [htr_spk'] at htr_spk; subst htr_spk
        obtain ⟨pqsk, _, hpqk, htr_pqk, hh3, _⟩ := bind_some_inv hh2
        obtain ⟨hat_pqk, htr_pqk'⟩ := getKey_some_inv hpqk; rw [htr_pqk'] at htr_pqk; subst htr_pqk
        have hopk_none : kh.opk = none := by
          cases hopk_kh : kh.opk with
          | none => rfl
          | some oi =>
            rw [hopk_kh] at hh3; dsimp only at hh3
            obtain ⟨_, _, hopk_g, _, _, _⟩ := bind_some_inv hh3
            obtain ⟨hat_opk, _⟩ := getKey_some_inv hopk_g
            rw [hpqState₂, setupTr4_pqxdhState_eq] at hat_opk
            split at hat_opk <;> try (split at hat_opk <;> try (split at hat_opk <;> try (split at hat_opk)))
            all_goals simp [StP] at hat_opk
        rw [hopk_none] at hh3; dsimp only at hh3
        obtain ⟨opkSk, tr_opk, hopk_p, htr_opk, hh4, _⟩ := bind_some_inv hh3
        rw [Traceful.run_pure] at hopk_p htr_opk; injection hopk_p with hopk_p; subst opkSk; subst tr_opk
        obtain ⟨⟨ikAPk, vkA⟩, tr_reg, hreg, htr_reg, hh5, _⟩ := bind_some_inv hh4
        obtain ⟨honA, hat_reg, htr_reg'⟩ := lookupIdentity_some_inv hreg; rw [htr_reg'] at htr_reg; subst tr_reg
        obtain ⟨ek₂, tr_ek, hek, htr_ek, hh6, _⟩ := bind_some_inv hh5
        obtain ⟨hat_ek, htr_ek'⟩ := receiveMessage_some_inv hek; rw [htr_ek'] at htr_ek; subst tr_ek
        obtain ⟨ct₂, tr_ct, hct, htr_ct, hh7, _⟩ := bind_some_inv hh6
        obtain ⟨hat_ct, htr_ct'⟩ := receiveMessage_some_inv hct; rw [htr_ct'] at htr_ct; subst tr_ct
        obtain ⟨_, tr_can, hgd_can, htr_can, hh8, _⟩ := bind_some_inv hh7
        have hcan : isCanonicalKey ek₂ = true := guard_some_inv hgd_can
        rw [_root_.guard, if_pos' hcan, Traceful.run_pure] at htr_can; subst tr_can
        dsimp only at hh8
        rcases hagree : bobAgreement ikB spkSk pqsk none ikAPk ek₂ ct₂ with _ | keys₂ <;> rw [hagree] at hh8
        · simp [Traceful.run_failure] at hh8
        · dsimp only at hh8
          have hikB_eq : ikB = randTerm 5 32 := by
            have h := hat_ik; rw [hpqState₂, setupTr4_pqxdhState_eq] at h
            split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
            all_goals simp [StP] at h
            exact h.symm
          subst hikB_eq
          have hspk_eq : spkSk = randTerm 10 32 := by
            have h := hat_spk; rw [hpqState₂, setupTr4_pqxdhState_eq] at h
            split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
            all_goals simp [StP] at h
            exact h.symm
          subst hspk_eq
          have hpqsk_eq : pqsk = randTerm 16 64 := by
            have h := hat_pqk; rw [hpqState₂, setupTr4_pqxdhState_eq] at h
            split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
            all_goals simp [StP] at h
            exact h.symm
          subst hpqsk_eq
          have hikA_eq : ikAPk = DiffieHellman.dhPk (randTerm 0 32) := hregA₂ _ _ _ _ hat_reg
          subst hikA_eq
          have hh_runs := Runs.bobHandshake hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
          have ho_eq : o_hs = bobOut (randTerm 5 32) (randTerm 10 32) (randTerm 16 64)
              (DiffieHellman.dhPk (randTerm 0 32)) ek₂ ct₂ keys₂ :=
            Option.some.inj (hhs_orig.symm.trans hh_runs.1)
          have htr_hs_eq : tr_hs = tr₂ := htr_hs.symm.trans hh_runs.2
          rw [ho_eq, htr_hs_eq] at hr1
          obtain ⟨msg₂, tr_m, hmsg_r, htr_m, hr2, _⟩ := bind_some_inv hr1
          obtain ⟨t₂, hat_msg, hparse₂, hver₂, htr_m'⟩ := receiveSignalMsg_some_inv hmsg_r
          rw [htr_m'] at htr_m; subst tr_m
          set st0 := bobSt0 "alice" (randTerm 5 32) (randTerm 10 32)
            (DiffieHellman.dhPk (randTerm 0 32)) keys₂ msg₂
          obtain ⟨⟨st'₂, c₂, _⟩, tr_erc, herc, htr_erc, hr3, _⟩ := bind_some_inv hr2
          have hlow₂ : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey = false := by
            cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey
            · rfl
            · rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
              unfold recvChainFor findRecvChain at herc; dsimp only [List.find?] at herc
              rw [hlo] at herc; simp [Traceful.run_failure] at herc
          have herc_runs := Runs.ensureReceiverChain_ratchet (tr := tr₂) (st := st0) (pk := msg₂.ratchetKey) rfl hlow₂
          have herc_pair := Option.some.inj (herc.symm.trans herc_runs.1)
          have hrs₂ : ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32) = (st'₂, c₂) :=
            Prod.ext (congrArg Prod.fst herc_pair).symm
              (congrArg (fun x => x.2.1) herc_pair).symm
          have htr_erc' : tr_erc = tr₂.append (RndE 32) := htr_erc.symm.trans herc_runs.2
          subst htr_erc'; dsimp only at hr3
          rcases hcons₂ : consumeMessageKey c₂ msg₂.counter with _ | ⟨seed₂, c'₂⟩ <;> rw [hcons₂] at hr3
          · simp [Traceful.run_failure] at hr3
          · dsimp only at hr3
            rcases hrecv₂ : Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet spqrIdx with _ | ⟨spqr'₂, key₂⟩ <;>
              rw [hrecv₂] at hr3
            · simp [Traceful.run_failure] at hr3
            · dsimp only at hr3
              obtain ⟨_, tr_k2, _, htr_k2, hr4, _⟩ := bind_some_inv hr3
              rw [(Runs.sendMessage _ _).2] at htr_k2; subst htr_k2
              obtain ⟨pq₂, _, hrpq₂, htr_pq2, hr5, _⟩ := bind_some_inv hr4
              obtain ⟨hat_pq₂, htr_pq2'⟩ := receiveMessage_some_inv hrpq₂
              rw [htr_pq2'] at htr_pq2; subst htr_pq2
              obtain ⟨m₂, _, hvmd, _, _, _⟩ := bind_some_inv hr5
              unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
              obtain ⟨_, _, hgd_mac, htr_mac, hdec_r, _⟩ := bind_some_inv hvmd
              have hmac₂ : msg₂.mac = computeMac (trMsgKeys pq₂ seed₂).macKey st'₂.peerIk st'₂.myIk msg₂.wire :=
                guard_some_inv hgd_mac
              rw [_root_.guard, if_pos' hmac₂, Traceful.run_pure] at htr_mac; subst htr_mac
              have hdec₂ : SymEnc.symDec (trMsgKeys pq₂ seed₂).cipherKey (trMsgKeys pq₂ seed₂).iv msg₂.ciphertext =
                  some m₂ := by
                rcases hd : SymEnc.symDec (trMsgKeys pq₂ seed₂).cipherKey (trMsgKeys pq₂ seed₂).iv msg₂.ciphertext with _ | x <;>
                  rw [hd] at hdec_r
                · simp [MonadLift.monadLift, MonadLiftT.monadLift, errToOption] at hdec_r
                · simp [MonadLift.monadLift, MonadLiftT.monadLift, errToOption] at hdec_r
                  exact congrArg some hdec_r
              set stB₁ : TRState := { st'₂ with recv := setRecvChain st'₂.recv c'₂, spqr := spqr'₂ }
              have hruns₂ := Runs.bobStart hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
                hat_msg hparse₂ hver₂ hlow₂ hrs₂ hcons₂ hrecv₂ hat_pq₂ hmac₂ hdec₂ (stOut := stB₁) rfl
              have hbobOpk : bobOpkPk "bob" kh tr₂ = none := by simp [bobOpkPk, hopk_none]
              have hrec_terms : received tr₂ [mh.ek, mh.ct, mh.msg] = [ek₂, ct₂, t₂] := by
                simp only [received, List.filterMap,
                  getMessageSentAt_of_at?_net hat_ek,
                  getMessageSentAt_of_at?_net hat_ct,
                  getMessageSentAt_of_at?_net hat_msg]
              dsimp only [stepView] at hv_eq
              rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hbobOpk] at hv_eq
              dsimp only [bobVis, Option.toList] at hv_eq
              rw [List.append_nil, hrec_terms, List.cons_append, List.cons_append] at hv_eq
              have hinp_eq : inp = ⟨.recv, [ek₂, ct₂, t₂], .preKeyRecv, none⟩ :=
                (List.cons.inj (hv_split.symm.trans hv_eq)).1
              subst hinp_eq
              dsimp only [ev2_m2] at hrf; rw [out1M2Raw_eq] at hrf
              dsimp only [ReadsFaithfully] at hrf
              obtain ⟨_, _, _, _, p', hp'_parse, hfi⟩ := hrf
              have hp_eq : p' = p := Option.some.inj (hp'_parse.symm.trans hp_parse); subst p'
              obtain ⟨msg₂', hparse₂', _, _, _, _, _, _, hfi_cnt, _⟩ := hfi
              have hmsg₂_eq : msg₂' = msg₂ := Option.some.inj (hparse₂'.symm.trans hparse₂); subst msg₂'
              have hcnt₀ : msg₂.counter = 0 := by
                rw [hp_cnt] at hfi_cnt
                exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfi_cnt)
              have hc₂_idx : c₂.index = 0 := by
                have h2 := (Prod.mk.inj hrs₂.symm).2
                rw [h2]
              have hskip_eq : ∀ t s pk child, skipTr t s pk c₂ child msg₂.counter = t := by
                intro t s pk child; unfold skipTr; rw [hcnt₀, hc₂_idx]
                simp [DY.Libsignal.TripleRatchet.logSkippedKeys, Traceful.run_pure]
              have hnext₂ : (Step.bobStart "bob" "alice" kh regA mh pqH spqrIdx).next tr₂ =
                  bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ := by
                dsimp only [Step.next, Step.toInput]
                erw [stepIn_next, hruns₂.2]
                dsimp only [bobTr0]
                rw [hskip_eq, hcnt₀, hc₂_idx]
                rfl
              exact ⟨ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, spqr'₂, spqrIdx,
                hnext₂, hrecv₂⟩
      | _ => simp [Step.FitsCmd, ev2_m2] at hfits
  obtain ⟨ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, spqr'₂, idx₂, hnext₂, hrecv₂⟩ := hs₂_inv
  set trB := bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂
  rw [hnext₂] at hswf₃ hm₃
  have hnet_trB : NetPubMac W L trB := netPubMac_bobTr0 hnet₂ hrecv₂
  have hno_trB : NoSkippedKeys trB :=
    noSkippedKeys_bobTr0 (noSkippedKeys_runSteps_invisible hinv₂ hno_trE₁)
  have hlen_trB : trB.length = tr₂.length + 9 := by
    simp only [trB, bobTr0, length_append_eq, Nat.add_assoc]
  have halice_trB : ∀ i st, trB.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := by
    intro i st hat
    dsimp only [trB] at hat
    rw [bobTr0_trState_eq] at hat
    split at hat
    · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₂] at hat
      exact halice_trE₁ i st hat
  -- Unpack Step 3 (`ev3_m2`, `bob send`)
  obtain ⟨pre₃, s₃, ss₄, v₃, vs₄, rfl, rfl, hinv₃, hrm₃, hm₄⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev3_m2.exit = some (0, out3M2Raw)) hm₃
  obtain ⟨hswf_pre₃, _, hs₃_lok, hswf₄⟩ := (stepsWF_append pre₃ (s₃ :: ss₄) trB).mp hswf₃
  set tr₃ := runSteps pre₃ trB
  obtain ⟨hnet₃, hlen₃⟩ := netPubMac_and_len_runSteps_invisible hinv₃ hswf_pre₃ hnet_trB
  obtain ⟨stH₃, cl₃, pqH₃, w₃_sent, hs₃_eq, hls₃, _, _⟩ :=
    runMatches_filter_send_send (rfl : ev3_m2.cmd = .send peerAddrAlice) hrm₃
  dsimp only [ev3_m2] at hs₃_eq; subst hs₃_eq
  obtain ⟨st₃, hat_st₃, rfl, hnext₃, hls₃', hexp₃, hedr₃⟩ :=
    messageEncrypt_pin_aux hs₃_lok hrm₃.2.2.2.2.1
  have hw₃_sent_eq : w₃_sent = encMsg st₃ (randTerm (tr₃.length + 1) cl₃)
      (Spqr.spqrSend st₃.spqr (randTerm (tr₃.length + 1) cl₃)).2.1
      (randTerm tr₃.length 32) := Option.some.inj (hls₃.symm.trans hls₃')
  subst hw₃_sent_eq
  have hwrap₃ : runWrapped ev3_m2 = false := by
    dsimp only [runWrapped, ev3_m2]; rw [out3M2Raw_eq]; decide +kernel
  obtain ⟨_, _, _, _, hok₃, _, hv₃_eq, inp₃, drs₃, outs₃, hv₃_split, _, _, houts₃, _, _⟩ := hrm₃
  dsimp only [stepView] at hv₃_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok₃ h), hexp₃, List.append_nil,
      hwrap₃, hedr₃] at hv₃_eq
  have hppk₃ : pendingPreKey tr₃ stH₃ = none := by
    cases hpp : pendingPreKey tr₃ stH₃ with
    | none => rfl
    | some _ =>
      unfold encSendEntry at hv₃_eq
      rw [hls₃', hpp, List.append_nil] at hv₃_eq
      unfold OutputsMatch at houts₃; dsimp only [ev3_m2] at houts₃
      obtain ⟨vo, rfl, hvo_bm⟩ := houts₃
      have hkind_send : vo.kind = .send := hvo_bm.1.symm
      have hmem_vo : vo ∈ inp₃ :: (drs₃ ++ [vo]) := by simp
      rw [hv₃_split.symm.trans hv₃_eq] at hmem_vo
      by_cases hcl0 : cl₃ = 0 <;> simp [hcl0, rngEntry] at hmem_vo
      · subst hmem_vo; cases hkind_send
      · rcases hmem_vo with rfl | rfl <;> cases hkind_send
  have hese₃ : encSendEntry tr₃ ((Step.messageEncrypt "bob" stH₃ cl₃ (tr₃.length + 2)).next tr₃)
      stH₃ false =
      [⟨.send, [encMsg st₃ (randTerm (tr₃.length + 1) cl₃)
        (Spqr.spqrSend st₃.spqr (randTerm (tr₃.length + 1) cl₃)).2.1
        (randTerm tr₃.length 32)], .whisper, none⟩] := by
    unfold encSendEntry; rw [hls₃', hppk₃]
  rw [hese₃, List.cons_append] at hv₃_eq
  have hinp₃_eq : inp₃ = ⟨.pt, [randTerm tr₃.length 32], .single, none⟩ :=
    (List.cons.inj (hv₃_split.symm.trans hv₃_eq)).1
  subst hinp₃_eq
  have houts₃_k : ∃ v, outs₃ = [v] ∧ v.kind = .send := by
    unfold OutputsMatch at houts₃; dsimp only [ev3_m2] at houts₃
    obtain ⟨vo, rfl, hvo⟩ := houts₃; exact ⟨vo, rfl, hvo.1.symm⟩
  obtain ⟨_, houts₃_eq⟩ := drs_outs_of_stepView_send houts₃_k (hv₃_split.symm.trans hv₃_eq)
  unfold OutputsMatch at houts₃; dsimp only [ev3_m2] at houts₃
  rw [houts₃_eq] at houts₃
  obtain ⟨vo₃, hvo₃_eq, hbm_out₃⟩ := houts₃
  have hvo₃ := List.singleton_injective hvo₃_eq.symm
  subst hvo₃
  dsimp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry] at hbm_out₃
  rw [out3M2Raw_eq, out3M2_split_eq.1] at hbm_out₃
  set m₃ := randTerm tr₃.length 32
  set c₃ := randTerm (tr₃.length + 1) cl₃
  set pq₃ := (Spqr.spqrSend st₃.spqr c₃).2.1
  set w₃ := encMsg st₃ c₃ pq₃ m₃
  have hg_w₃ : gamma interp S g w₃ = body3M2Bytes := by
    obtain ⟨t_w, ht_w, htag_w⟩ := hbm_out₃.2
    rw [List.singleton_injective ht_w]
    exact (List.cons.inj htag_w).2.symm
  set keys₃ := trMsgKeys pq₃ (kdfCk st₃.cks).2
  set wire₃ := DY.Libsignal.TripleRatchet.trHonestWireMsg (DiffieHellman.dhPk st₃.dhs) st₃.ns st₃.pn
    (SymEnc.symEnc keys₃.cipherKey keys₃.iv m₃) (Spqr.spqrSend st₃.spqr c₃).2.2
  set mac₃ := computeMac keys₃.macKey st₃.myIk st₃.peerIk wire₃
  have hsplit_w₃ : gamma interp S g wire₃ ++ gamma interp S g mac₃ = wire3M2Bytes ++ mac3M2Bytes := by
    simpa [w₃, encMsg, gamma_concat] using hg_w₃.trans out3M2_split_eq.2.1
  have hg_wire₃ : gamma interp S g wire₃ = wire3M2Bytes :=
    (append_inj_of_right_len (gamma_computeMac_len8 S g hReal _ _ _ _)
      out3M2_split_eq.2.2.2.2.2 hsplit_w₃).1
  set trE₃ := encTrCl tr₃ "bob" stH₃ st₃ cl₃
  rw [hnext₃] at hswf₄ hm₄
  have hL_tr₃ : L tr₃.length := by
    refine ⟨?_, ?_⟩ <;>
      (dsimp only [tr₃, tr₂, tr₁, tr₀] at hlen₃ hlen_trB hlen₂ hlen_trE₁ hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega)
  have hnet_trE₃ : NetPubMac W L trE₃ := netPubMac_encTrCl hnet₃ hL_tr₃ (Or.inr hg_wire₃)
  have hno_trE₃ : NoSkippedKeys trE₃ :=
    noSkippedKeys_encTrCl (noSkippedKeys_runSteps_invisible hinv₃ hno_trB)
  have halice_trE₃ : ∀ i st, trE₃.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := by
    intro i st hat
    dsimp only [trE₃] at hat
    rw [encTrCl_trState_eq] at hat
    split at hat
    · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₃] at hat
      exact halice_trB i st hat
  -- Unpack Step 4 (`ev4_m2`, `alice recv` on `in4M2Raw`) and derive the `PubMac` contradiction
  obtain ⟨pre₄, s₄, ss₅, _, _, rfl, rfl, hinv₄, hrm₄, _⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev4_m2.exit = some (0, pt3M2Raw)) hm₄
  obtain ⟨hswf_pre₄, _, _, _⟩ := (stepsWF_append pre₄ (s₄ :: ss₅) trE₃).mp hswf₄
  set tr₄ := runSteps pre₄ trE₃
  obtain ⟨hnet₄, _⟩ := netPubMac_and_len_runSteps_invisible hinv₄ hswf_pre₄ hnet_trE₃
  have hno₄ : NoSkippedKeys tr₄ := noSkippedKeys_runSteps_invisible hinv₄ hno_trE₃
  cases s₄ with
  | bobStart b a kh regA mh pqH spqrIdx =>
    obtain ⟨_, _, _, _, hok₄, _, hv₄_eq, inp₄, _, _, hv₄_split, hinp₄, _, _, _, _⟩ := hrm₄
    dsimp only [stepView, bobVis] at hv₄_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok₄ h), List.cons_append] at hv₄_eq
    have hinp₄_eq := (List.cons.inj (hv₄_split.symm.trans hv₄_eq)).1
    subst hinp₄_eq
    dsimp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry, ev4_m2] at hinp₄
    rw [in4M2Raw_eq] at hinp₄
    rcases _ : received tr₄ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₄).toList with
      _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
      simp_all [DY.Libsignal.Composed.Refinement.PreKeyRecvOpkMatches,
        DY.Libsignal.Composed.Refinement.OpkNamed, in4M2_split_eq.2.2.2.2.2]
  | messageDecryptSkipped _ _ _ _ _ _ =>
    exact not_messageDecryptSkipped_of_noSkippedKeys hno₄ hrm₄.2.2.2.2.1
  | messageDecrypt me stH msgH pqH idx =>
    obtain ⟨st₄, raw, msg, hme, hat_st₄, hat_msg₄, hparse₄, hrf₄, hcases₄⟩ :=
      messageDecrypt_inv_gen hrm₄
    dsimp only [ev4_m2] at hme; subst hme
    rw [runSteps_invisible_at?_trState hinv₄] at hat_st₄
    obtain ⟨hnot_rk₄, hnot_recv₄⟩ := halice_trE₃ stH st₄ hat_st₄
    have hraw_pub : PubMac W L raw :=
      PubMac.of_attackerKnows hnet₄ (getMessageSentAt_attackerKnows (getMessageSentAt_of_at?_net hat_msg₄))
    have hmac_pub : PubMac W L msg.mac := pubMac_mac_of_parseTrSignalMsg hraw_pub hparse₄
    have hwrap₄ : runWrapped ev4_m2 = false := by
      dsimp only [runWrapped, ev4_m2]; rw [in4M2Raw_eq]; decide +kernel
    rw [hwrap₄] at hrf₄
    dsimp only [ReadsFaithfully, ev4_m2] at hrf₄
    rw [in4M2Raw_eq, in4M2_split_eq.1] at hrf₄
    obtain ⟨_, _, _, hmsg_f⟩ := hrf₄
    obtain ⟨hg_wire₄, _, _, _⟩ := hmsg_f msg hparse₄
    rw [in4M2_split_eq.2.2.1] at hg_wire₄
    have hnot_W₄ : ¬ W msg.wire := by
      rintro (h1 | h3)
      · have hlen := congrArg List.length (hg_wire₄.symm.trans h1)
        rw [in4M2_split_eq.2.2.2.2.1] at hlen
        have hl1 : wire1M2Bytes.length = 151 := by decide
        rw [hl1] at hlen; omega
      · have hlen := congrArg List.length (hg_wire₄.symm.trans h3)
        rw [in4M2_split_eq.2.2.2.2.1, out3M2_split_eq.2.2.2.2.1] at hlen
        omega
    rcases hcases₄ with ⟨c, seed, c', pq, hfind, hcons, hmac⟩ | ⟨st', c, seed, c', pq, _, hrs, hcons, hmac⟩
    · have hc_mem : c ∈ st₄.recv := List.mem_of_find?_eq_some hfind
      have hnot_seed := not_pubMac_seed_of_consume (hnot_recv₄ c hc_mem) hcons
      rw [hmac] at hmac_pub
      rcases PubMac.inv_computeMac hmac_pub with hmk | hw
      · exact PubMac.not_trMsgKeys_macKey pq hnot_seed hmk
      · exact hnot_W₄ hw
    · have hc_eq : c = (ratchetState st₄ msg.ratchetKey (rnd tr₄.length 32)).2 :=
        (Prod.mk.inj hrs.symm).2
      have hnot_ck : ¬ PubMac W L c.chainKey := by
        rw [hc_eq]; dsimp only [ratchetState]
        exact PubMac.not_createChain_snd _ _ hnot_rk₄
      have hnot_seed := not_pubMac_seed_of_consume hnot_ck hcons
      rw [hmac] at hmac_pub
      rcases PubMac.inv_computeMac hmac_pub with hmk | hw
      · exact PubMac.not_trMsgKeys_macKey pq hnot_seed hmk
      · exact hnot_W₄ hw
  | _ => exact absurd hrm₄.2.2.1 (by simp [Step.FitsCmd, ev4_m2])

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains
