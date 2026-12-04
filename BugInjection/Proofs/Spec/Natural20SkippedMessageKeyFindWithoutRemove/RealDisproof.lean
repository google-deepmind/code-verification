/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Nonvacuity
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Real-Primitive Double-Leak Refutation (`¬ Explains`) for `natural-20-skipped-message-key-find-without-remove`

Proves `not_explains_trace_real` on `N20SkippedMessageKeyFindWithoutRemoveCli.trace` under
`CliSetupMatchesRealPinned setup iw r`:

1. Splitting after Calls `0..4` (`[.run ev0, ..., .run ev4]`) preserves `OnlyBobPq`, `PkiUnchanged`,
   and `NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5))` through Call `3` (`bobStart` at
   counter `1`), matching `BobDone` to Call `0`'s unique `AliceDone` via `spqrInv_of_reachable` to
   pin `w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm (tr0_pre.length + 1) 32)).1` and refute
   `KyberMismatchOn` via `not_kyberMismatchOn_of_kemEncap_bounded` (`RealCertA` + `RealCertA2`).
2. Commuting `gamma interp S g` under `RealPrimsMatch interp` pins Bob's post-Call-3 `TRState` keys
   to `lit_rkB3`, `dagBytes 127`, `lit_cksB3`, and `[lit_stA2Cks]`, and Call `4`
   (`messageDecryptSkipped`, forced by `bobStep_c1_contradiction_or_advances_real`) marks the unique
   `SkippedKeyStored` event `skIdx0` used while updating only `spqr`.
3. Leak `1` (`leakSeed0 = lit_seed1`, `32` B, ending in `0x1b`) differs from Bob's setup secrets and
   all active DR keys (raw and `clamp`ed), forcing `Step.exposeSpqr "bob"` and pinning
   `(gamma interp S g stB4.spqr).length = 32`, contradicting Leak `2` (`leakSpqr.length = 363`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (AliceHandshakeOut KeyKind PQXDHEvent PQXDHState agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (KeyComponent RecvChain TREvent TRSignalMsg TRState chainKeyAt createChain findRecvChain
   isCurrentSnapshot isSkippedChainCurrent kdfCk messageDecrypt messageDecryptSkipped
   receiverKeyUsedB setRecvChain)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch Explains Ghost GhostAndSemMatchSetup
   GhostWF KyberMismatchOn MatchesEventsAt Move OpaqueSymbolSemantics OutputsMatch
   ProtocolSetup ReadsFaithfully RunMatches RunRejected Step StepsWF VisEntry
   aliceVis bobOpkPk bobVis clamp clampByte exposures gamma kyberCoinEntries kyberDecapsBytes
   kyberKey nextBundleIds ofByteArray parsePreKeyWire randTerm received receivedPlaintext rngEntry
   runSteps runTrace runWrapped secretBytes setupPublic setupSecret setupTrace stepView)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberSk compKyberSs1)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr getEventAt_pq_iniAliceStartTr iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
  (evStop leakSeed0 leakSpqr setup skrSetup trace trace_eq)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
  (leakSeed0_eq leakSpqr_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_dhPk_real hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast hmacSha256Fast_eq_real
   interp_x25519Dh_real x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_of_kemEncap_bounded)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (NoPartyState PQEvEntry PkiUnchanged exposures_kind_leak noNewPartyState_runSteps_network
   noNewPartyState_step_other noPartyState_of_noNew noPartyState_setupTrace
   pkiUnchanged_runSteps_network pkiUnchanged_step_party pkiUnchanged_t4 pki_pin_reg pki_pin_st
   split_vis_recv_rng step_next_bobStart step_ok_decrypt step_ok_decryptSkipped
   step_ok_encryptAbort_false t1_t2_t3_t4_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (clamp_length explains_append_split step_next_exposeKey step_next_exposeSpqr stepsWF_append_right)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (BobPostReal NoBobBefore3 bobPostReal_runSteps_invisible bobStart_ev3_establishes_bobPostReal
   bobStep_c1_contradiction_or_advances_real cert_cksB3 cert_dh1 cert_dh2 cert_dh3 cert_dhBob
   cert_dhInit cert_dhsAPk cert_dhsBPk cert_ikAPk cert_ikBPk cert_keysRk cert_kyber_dec
   cert_kyber_enc cert_pqPrk cert_rkB3 cert_spkBPk cert_stA0Cks cert_stA0Prk cert_stA0Rk
   cert_stA1Cks cert_stA2Cks cert_stBPrk compKyberRow1_encaps_decaps dagBytes
   dagBytes70_eq_compKyberCt1 dagBytes71_eq_compKyberSs1 ev0 ev0CoinsLit ev0_coins_eq_lit
   ev1 ev2 ev3 ev4 getEntry_trEv_some getLocalState_tr_some getMessageSentAt_eq_of_at?
   guardTrace_tr_some guard_some invisible_step_eq_network lit_cksB3 lit_dhsAPk lit_ekPk
   lit_ikAPk lit_ikBPk lit_keysRk lit_rkB3 lit_seed1 lit_spkBPk lit_stA0Cks lit_stA0Rk
   lit_stA1Cks lit_stA2Cks
   logEvent_tr_run mem_bobDoneBaseKeys_of_loggedAt msg_c1_counter_of_decVis_runMatches
   noBobBefore3_alice_step noBobBefore3_runSteps_invisible noBobBefore3_setupTrace
   no_runRejected_ev0 no_runRejected_ev1 no_runRejected_ev2 no_runRejected_ev3 no_runRejected_ev4
   not_decryptInMemory_c1_real p_c1 p_c2 parsePreKeyWire_ev3 parsePreKeyWire_ev4 pqxdhLblFast
   receiveSignalMsg_some runWrapped_ev3 runWrapped_ev4 run_bind_isSome sendMessage_run
   setup_kyberPk_eq_compKyberPk setup_kyberSk_eq_compKyberSk step_of_init_alice step_of_recv_bob
   step_of_send_alice storeLocalState_tr_run wrLblFast)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.Base (runSteps_append)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (aliceStart_ok_trOfOut run_bind_pure_snd stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (logEvent_snd_eq setupPublic_6_bridge storeLocalState_tr_snd_eq)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB pqskB spkB t4)
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace
  (CEvE NetE PQEvE PQXDHStEntry PQStE Preserves RndE TREntry TREvE TRStE TRStEntry aliceOut
   at?_append_cases eventLoggedAt_here eventLoggedAt_mono getLocalState_pq_fst
   getLocalState_pq_snd proj_inj_eq run_bind_fst run_bind_snd)
open Symbolic.Swarm.CREF
  (StOpt aliceStartTrOfOut aliceStart_next_cases b5_aliceStart_next bks_getEventAt_of_le
   bks_stored_of_getLocalState bobRatchetedChain bobRatchetedSt bobStartPreSkipTr bobStartTr
   exposures_aliceStartTrOfOut isCurrentSnapshot_false_of_later length_iniAliceStartTr
   rpkBH_trStateStoredAt_bobStartTr rpkR_finalSt rpkT_bobStart_inv rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.CliPure (newRandoms_bobStartTr receivedPlaintext_bobStartTr)
open Symbolic.Swarm.CREF.TR
  (AppendsOnlyExposure Runs compromise_vis createChainKeyBytes dhAgreeBytes
   exposeKey_next_eq exposeSpqr_appendsOnlyExposure exposeSpqr_next_eq gamma_agree
   gamma_createChain_snd gamma_hkdfBlock1 gamma_hmac gamma_kdfCk_fst
   gamma_kemSS_of_not_implicitReject gamma_pqxdhIkm gamma_pqxdhKdf gamma_rand gamma_setupSecret
   gamma_whisperRatchet getLocalState_fst_of_appendsOnlyExposure getLocalState_snd
   hkdfBlock1Bytes hkdfBlock2Bytes isCurrentSnapshot_of_appendsOnlyExposure pqxdhIkmBytes
   setupSecret_eq setupTrace_eq setupTr1 setupTr2 setupTr3 setupTr4 visOf_exposeKey_ckr
   visOf_exposeKey_cks visOf_exposeKey_dhs visOf_exposeKey_rk visOf_exposeSpqr)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_eq_none_of_le getEventAt_append_non_entry)

private theorem ev3_coins_take32 : ev3.coins.take 32 = dagBytes 127 := by
  decide +kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Fast Literal Reductions & Key Non-Collision Checks -/

private theorem leakSeed0_eq_lit : leakSeed0 = lit_seed1 :=
  leakSeed0_eq.trans (by decide +kernel)

private theorem leakSpqr_length : leakSpqr.length = 363 := by
  rw [leakSpqr_eq]; decide +kernel

private theorem lit_seed1_ne_clamp (y : HwBytes) : lit_seed1 ≠ clamp y := by
  unfold clamp
  split
  · next hlen =>
    intro heq
    have h31 := congrArg (fun l => l[31]?) heq
    have hb : 31 < y.length := by omega
    have h31y : y[31]? = some (y[31]'hb) := List.getElem?_eq_getElem hb
    rw [List.getElem?_mapIdx, h31y] at h31
    dsimp only [Option.map, clampByte] at h31
    simp only [show (31 : Nat) ≠ 0 by decide, ↓reduceIte,
      show lit_seed1[31]? = some 0x1b#8 by decide +kernel, Option.some.injEq] at h31
    have hbit : ((((y[31]'hb) &&& 0x7f#8) ||| 0x40#8) &&& 0x40#8) = (0x1b#8 &&& 0x40#8) :=
      congrArg (· &&& 0x40#8) h31.symm
    generalize y[31]'hb = b at hbit
    revert b hbit; decide
  · next hlen =>
    intro heq
    exact hlen (heq ▸ by decide +kernel)

private theorem lit_seed1_ne_bob_keys :
    lit_seed1 ≠ setup.bobId ∧
    lit_seed1 ≠ setup.spk ∧
    lit_seed1 ≠ setup.kyberSec ∧
    lit_seed1 ≠ lit_rkB3 ∧
    lit_seed1 ≠ dagBytes 127 ∧
    lit_seed1 ≠ lit_cksB3 ∧
    lit_seed1 ≠ lit_stA2Cks := by
  decide +kernel

private theorem n20_key_lengths :
    setup.aliceId.length = 32 ∧
    setup.bobId.length = 32 ∧
    setup.spk.length = 32 ∧
    setup.kyberPk.length = 1568 ∧
    (setup.kyberSec.drop 1).length = 3168 ∧
    setup.kyberSec.length = 3169 ∧
    lit_ekPk.length = 32 ∧
    lit_dhsAPk.length = 32 ∧
    (dagBytes 127).length = 32 ∧
    lit_rkB3.length = 32 ∧
    lit_cksB3.length = 32 ∧
    lit_stA2Cks.length = 32 ∧
    lit_keysRk.length = 32 ∧
    lit_stA0Rk.length = 32 ∧
    (dagBytes 69).length = 32 ∧
    lit_seed1.length = 32 := by
  decide +kernel

private theorem p_c2_wire_pins :
    p_c2.inner.counter.toNat = 1 ∧
    (p_c2.baseKey.drop 1).take 32 = lit_ekPk ∧
    p_c2.inner.senderRatchetKey.bytes.toList = lit_dhsAPk ∧
    p_c2.kyberCiphertext = some (kyberKey compKyberCt1) := by
  decide +kernel

private theorem tr_pqxdhLabelBytes_eq :
    Symbolic.Swarm.CREF.TR.pqxdhLabelBytes = pqxdhLblFast := by
  unfold Symbolic.Swarm.CREF.TR.pqxdhLabelBytes ofByteArray
  conv_lhs => rw [← String.ofList_toList (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024")]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]
  decide +kernel

private theorem tr_whisperRatchetBytes_eq :
    Symbolic.Swarm.CREF.TR.whisperRatchetBytes = wrLblFast := by
  unfold Symbolic.Swarm.CREF.TR.whisperRatchetBytes ofByteArray
  conv_lhs => rw [← String.ofList_toList (s := "WhisperRatchet")]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]
  decide +kernel

private theorem hkdfBlock1Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock1Bytes (sha256CompressFunction interp) prk info = hkdfBlock1Fast prk info := by
  unfold hkdfBlock1Bytes hkdfBlock1Fast
  exact hmacSha256Fast_eq_real hReal _ _

private theorem hkdfBlock2Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock2Bytes (sha256CompressFunction interp) prk info = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Bytes hkdfBlock2Fast
  rw [forceListBV8_eq, hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal]

private theorem gamma_createChain_fst_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).1 =
      hkdfBlock1Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        wrLblFast := by
  unfold createChain DY.Libsignal.TripleRatchet.kdfRk
  dsimp only
  rw [gamma_hkdfBlock1, hkdfBlock1Bytes_eq_fast hReal, gamma_hmac,
      hmacSha256Fast_eq_real hReal, gamma_agree interp hEq,
      interp_x25519Dh_real hReal hOur hTheir, gamma_whisperRatchet,
      tr_whisperRatchetBytes_eq]

private theorem gamma_createChain_snd_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).2 =
      hkdfBlock2Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        wrLblFast := by
  rw [gamma_createChain_snd interp hEq]
  unfold createChainKeyBytes dhAgreeBytes
  rw [hkdfBlock2Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal,
      interp_x25519Dh_real hReal hOur hTheir, tr_whisperRatchetBytes_eq]

private theorem kyberDecaps_compKyberCt1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp)
    (hsk : r.kyberSecB.drop 1 = compKyberSk) :
    (kyberDecapsBytes interp r compKyberCt1).getD [] = compKyberSs1 := by
  have hsk_len : (r.kyberSecB.drop 1).length = 3168 := by
    rw [hsk]; decide +kernel
  let skV : List.Vector (BitVec 8) 3168 := ⟨r.kyberSecB.drop 1, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨compKyberCt1, compKyberCt1_length⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol [r.kyberSecB.drop 1, compKyberCt1] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList = compKyberSs1 := by
    change CryptoGames.MLKEM.kyber1024Decaps (r.kyberSecB.drop 1) compKyberCt1 = compKyberSs1
    rw [hsk]
    exact compKyberRow1_encaps_decaps.2
  unfold kyberDecapsBytes
  rw [hdec, hdec_vec]
  rfl

/-! ## 2. `OnlyBobPq` Preservation -/

def OnlyBobPq (r : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ idx st, (tr.at? idx : Option PQXDHStEntry) = some ⟨⟨"bob", st⟩⟩ →
    st = { kind := .identity, sk := setupSecret r 1 } ∨
    st = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
    st = { kind := .pqPrekey, sk := setupSecret r 4 }

private theorem onlyBobPq_nil (r : ProtocolSetup) : OnlyBobPq r DY.Trace.nil := by
  intro idx st hat
  simp [DY.Trace.at?, DY.Trace.length_eq_1] at hat

private theorem onlyBobPq_append_other {E : Type} [ExecTraceTypes.Has E] {r : ProtocolSetup}
    {tr : ExecTrace} (h : OnlyBobPq r tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQXDHStEntry) = none) :
    OnlyBobPq r (tr.append e) := by
  intro idx st hat
  rcases at?_append_cases hat with ⟨_, hat₀⟩ | ⟨_, hproj⟩
  · exact h idx st hat₀
  · rw [hnone] at hproj; cases hproj

private theorem onlyBobPq_append_pqSt_ne {r : ProtocolSetup} {tr : ExecTrace}
    (h : OnlyBobPq r tr) (p : Participant) (hp : p ≠ "bob") (st₀ : PQXDHState) :
    OnlyBobPq r (tr.append (PQStE p st₀)) := by
  intro idx st hat
  rcases at?_append_cases hat with ⟨_, hat₀⟩ | ⟨_, hproj⟩
  · exact h idx st hat₀
  · simp only [PQStE, proj_inj_eq, Option.some.injEq] at hproj
    injection hproj with h1; injection h1 with hp_eq _
    exact absurd hp_eq hp

private theorem onlyBobPq_append_pqSt_bob {r : ProtocolSetup} {tr : ExecTrace}
    (h : OnlyBobPq r tr) (st₀ : PQXDHState)
    (hst₀ : st₀ = { kind := .identity, sk := setupSecret r 1 } ∨
            st₀ = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
            st₀ = { kind := .pqPrekey, sk := setupSecret r 4 }) :
    OnlyBobPq r (tr.append (PQStE "bob" st₀)) := by
  intro idx st hat
  rcases at?_append_cases hat with ⟨_, hat₀⟩ | ⟨_, hproj⟩
  · exact h idx st hat₀
  · simp only [PQStE, proj_inj_eq, Option.some.injEq] at hproj
    injection hproj with h1; injection h1 with _ hst
    exact hst.symm ▸ hst₀

private theorem onlyBobPq_setupTrace {r : ProtocolSetup}
    (halice : r.alice = "alice") (hbob : r.bob = "bob") (hopk : r.withOpk = false) :
    OnlyBobPq r (setupTrace r) := by
  have hne : r.alice ≠ r.bob := by rw [halice, hbob]; decide
  have hs := setupSecret_eq r hne
  have hs1 : setupSecret r 1 = randTerm 5 32 := hs.2.1
  have hs2 : setupSecret r 2 = randTerm 10 32 := hs.2.2.1
  have hs4 : setupSecret r 4 = randTerm 16 64 := hs.2.2.2.1
  rw [setupTrace_eq r hne, halice, hbob, hopk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : OnlyBobPq r (setupTr1 "alice") := by
    unfold setupTr1
    apply onlyBobPq_append_pqSt_ne _ "alice" (by decide)
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    exact onlyBobPq_nil r
  have h2 : OnlyBobPq r (setupTr2 "alice" "bob") := by
    unfold setupTr2
    apply onlyBobPq_append_pqSt_bob _ _ (.inl (congrArg (PQXDHState.mk .identity) hs1.symm))
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    exact h1
  have h3 : OnlyBobPq r (setupTr3 "alice" "bob") := by
    unfold setupTr3
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_pqSt_bob _ _ (.inr (.inl (congrArg (PQXDHState.mk .signedPrekey) hs2.symm)))
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    apply onlyBobPq_append_other _ _ rfl
    exact h2
  unfold setupTr4
  apply onlyBobPq_append_other _ _ rfl
  apply onlyBobPq_append_other _ _ rfl
  apply onlyBobPq_append_pqSt_bob _ _ (.inr (.inr (congrArg (PQXDHState.mk .pqPrekey) hs4.symm)))
  apply onlyBobPq_append_other _ _ rfl
  apply onlyBobPq_append_other _ _ rfl
  apply onlyBobPq_append_other _ _ rfl
  exact h3

private theorem preserves_prodCasesOn_b {Inv : ExecTrace → Prop} {α β γ : Type} (p : α × β)
    (f : α → β → Traceful γ) (hf : ∀ a b, Preserves Inv (f a b)) :
    Preserves Inv (Prod.casesOn p f) := by rcases p with ⟨a, b⟩; exact hf a b

private theorem preserves_optionCasesOn_b {Inv : ExecTrace → Prop} {α β : Type} (o : Option α)
    (noneCase : Traceful β) (someCase : α → Traceful β) (hn : Preserves Inv noneCase)
    (hs : ∀ a, Preserves Inv (someCase a)) : Preserves Inv (Option.casesOn o noneCase someCase) := by
  rcases o with _ | a; exact hn; exact hs a

private theorem preserves_genRand_bpq {r : ProtocolSetup} (n : Nat) :
    Preserves (OnlyBobPq r) (DY.Random.genRand n : Traceful DY.Bytes) :=
  fun tr hInv => (Runs.genRand tr n).2.symm ▸ onlyBobPq_append_other hInv (RndE n) rfl

private theorem preserves_sendMessage_bpq {r : ProtocolSetup} (m : DY.Bytes) :
    Preserves (OnlyBobPq r) (DY.Network.sendMessage m) :=
  fun tr hInv => (Runs.sendMessage tr m).2.symm ▸ onlyBobPq_append_other hInv (NetE m) rfl

private theorem preserves_storeLocalState_tr_bpq {r : ProtocolSetup} (p : Participant) (st : TRState) :
    Preserves (OnlyBobPq r) (DY.PersistentLocalState.storeLocalState p st) :=
  fun tr hInv => by
    rw [storeLocalState_tr_snd_eq]
    exact onlyBobPq_append_other hInv (TRStE p st) rfl

private theorem preserves_logEventPQ_bpq {r : ProtocolSetup} (ev : PQXDHEvent) :
    Preserves (OnlyBobPq r) (DY.ProtocolEvent.logEvent ev) :=
  fun tr hInv => (Runs.logEvent tr ev).2.symm ▸ onlyBobPq_append_other hInv (PQEvE ev) rfl

private theorem preserves_logEventC_bpq {r : ProtocolSetup} (ev : ComposedEvent) :
    Preserves (OnlyBobPq r) (DY.ProtocolEvent.logEvent ev) :=
  fun tr hInv => by rw [logEvent_snd_eq]; exact onlyBobPq_append_other hInv (CEvE ev) rfl

private theorem preserves_logEventTR_bpq {r : ProtocolSetup} (ev : TREvent) :
    Preserves (OnlyBobPq r) (DY.ProtocolEvent.logEvent ev) :=
  fun tr hInv => by rw [logEvent_snd_eq]; exact onlyBobPq_append_other hInv (TREvE ev) rfl

private theorem preserves_getKey_bpq {r : ProtocolSetup} (p : Participant) (h : Nat) (kind : KeyKind) :
    Preserves (OnlyBobPq r) (DY.Libsignal.PQXDH.getKey p h kind) :=
  Preserves.bind (Preserves.getLocalState_pq p h) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

private theorem preserves_lookupIdentity_bpq {r : ProtocolSetup} (p : Participant) (h : Nat) :
    Preserves (OnlyBobPq r) (DY.Libsignal.PQXDH.lookupIdentity p h) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Preserves.bind (Preserves.getEntry h) fun _ => ?_
  split
  · exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  · exact Preserves.failure

private theorem preserves_logMessageKeyAndStore_bpq {r : ProtocolSetup}
    (me : Participant) (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (dir : DY.Libsignal.TripleRatchet.KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32)
    (rIdx par : Nat) (st : TRState) :
    Preserves (OnlyBobPq r)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  Preserves.bind (preserves_logEventTR_bpq _) fun _ => preserves_storeLocalState_tr_bpq me st

private theorem preserves_dhRatchetStep_bpq {r : ProtocolSetup} (st : TRState) (pk : DY.Bytes) :
    Preserves (OnlyBobPq r) (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := by
  unfold DY.Libsignal.TripleRatchet.dhRatchetStep
  rcases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with _ | ⟨_, _⟩
  · exact Preserves.failure
  · exact Preserves.bind (preserves_genRand_bpq 32) fun _ => Preserves.pure _

private theorem preserves_ensureReceiverChain_bpq {r : ProtocolSetup} (st : TRState) (pk : DY.Bytes) :
    Preserves (OnlyBobPq r) (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain; split
  · exact Preserves.pure _
  · exact Preserves.bind (preserves_dhRatchetStep_bpq st pk) fun _ => Preserves.pure _

private theorem preserves_logSkippedKeys_bpq {r : ProtocolSetup}
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes)
    (rIdx src : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) :
    Preserves (OnlyBobPq r)
      (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k) := by
  induction k generalizing ck n with
  | zero => exact Preserves.pure _
  | succ k ih => exact Preserves.bind (preserves_logEventTR_bpq _) fun _ => ih _ _

local macro "onlyBobPq_tac" : tactic => `(tactic| repeat (first
  | with_reducible apply Preserves.bind | with_reducible apply preserves_prodCasesOn_b
  | with_reducible apply preserves_optionCasesOn_b | with_reducible apply Preserves.pure
  | with_reducible apply Preserves.failure | with_reducible apply preserves_genRand_bpq
  | with_reducible apply preserves_storeLocalState_tr_bpq
  | with_reducible apply preserves_sendMessage_bpq
  | with_reducible apply Preserves.getLocalState_tr | with_reducible apply Preserves.getLocalState_pq
  | with_reducible apply preserves_getKey_bpq | with_reducible apply preserves_lookupIdentity_bpq
  | with_reducible apply Preserves.receiveMessage | with_reducible apply Preserves.getEntry
  | with_reducible apply Preserves.receiveSignalMsg
  | with_reducible apply Preserves.verifyMacAndDecrypt | with_reducible apply preserves_dhRatchetStep_bpq
  | with_reducible apply preserves_ensureReceiverChain_bpq
  | with_reducible apply preserves_logSkippedKeys_bpq | with_reducible apply Preserves.guardP
  | with_reducible apply Preserves.monadLiftErr | with_reducible apply Preserves.guardTrace
  | with_reducible apply Preserves.requireTracePredicate
  | with_reducible apply Preserves.traceLength
  | with_reducible apply preserves_logMessageKeyAndStore_bpq
  | with_reducible apply preserves_logEventPQ_bpq | with_reducible apply preserves_logEventC_bpq
  | with_reducible apply preserves_logEventTR_bpq | split | with_reducible intro))

private theorem preserves_decryptInMemory_bpq {r : ProtocolSetup}
    (st0 : TRState) (msg : TRSignalMsg) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves (OnlyBobPq r)
      (DY.Libsignal.TripleRatchet.decryptInMemory st0 msg pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.decryptInMemory; onlyBobPq_tac

private theorem preserves_logRatchet_bpq {r : ProtocolSetup}
    (p : DY.Libsignal.TripleRatchet.PendingDecrypt) (me : Participant) :
    Preserves (OnlyBobPq r) (p.logRatchet me) := by
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet; onlyBobPq_tac

private theorem preserves_commit_bpq {r : ProtocolSetup}
    (p : DY.Libsignal.TripleRatchet.PendingDecrypt) (me : Participant)
    (par : Option Nat := none) :
    Preserves (OnlyBobPq r) (p.commit me par) := by
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
  cases par <;> (dsimp only; onlyBobPq_tac)

private theorem preserves_aliceHandshake_bpq {r : ProtocolSetup} (a b : Participant)
    (idStateIdx regIdxB : Nat) (h : DY.Libsignal.PQXDH.BundleHandles) :
    Preserves (OnlyBobPq r) (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake; onlyBobPq_tac

private theorem preserves_bobHandshake_bpq {r : ProtocolSetup} (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA ekIdx ctIdx : Nat) :
    Preserves (OnlyBobPq r) (DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake; onlyBobPq_tac

private theorem onlyBobPq_step_invisible_or_party {r : ProtocolSetup} {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .invisible ∨ s.cls = .party) (h : OnlyBobPq r tr) :
    OnlyBobPq r (s.next tr) := by
  cases s with
  | network msg =>
    rw [next_network]
    exact onlyBobPq_append_other h (NetE msg) rfl
  | aliceStart a b idStateIdx regIdxB bh =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh) := by
      unfold DY.Libsignal.Composed.aliceStart
      exact Preserves.bind (preserves_aliceHandshake_bpq a b idStateIdx regIdxB bh)
        fun _ => by onlyBobPq_tac
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | bobStart b a kh regIdxA mh pqIdx spqr =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqr) := by
      unfold DY.Libsignal.Composed.bobStart
      refine Preserves.bind (preserves_bobHandshake_bpq b a kh regIdxA mh.ek mh.ct) fun o => ?_
      refine Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg => ?_
      refine Preserves.bind (preserves_decryptInMemory_bpq _ msg pqIdx spqr) fun pending => ?_
      cases o.opk with
      | none =>
        dsimp only
        refine Preserves.bind Preserves.traceLength fun _ => ?_
        refine Preserves.bind (preserves_logEventPQ_bpq _) fun _ => ?_
        refine Preserves.bind (preserves_logRatchet_bpq pending b) fun _ => ?_
        refine Preserves.bind (preserves_logEventC_bpq _) fun _ => ?_
        exact preserves_commit_bpq pending b
      | some _ =>
        dsimp only
        refine Preserves.bind (Preserves.guardTrace _) fun _ => ?_
        refine Preserves.bind (preserves_logEventPQ_bpq _) fun _ => ?_
        refine Preserves.bind Preserves.traceLength fun _ => ?_
        refine Preserves.bind (preserves_logEventPQ_bpq _) fun _ => ?_
        refine Preserves.bind (preserves_logRatchet_bpq pending b) fun _ => ?_
        refine Preserves.bind (preserves_logEventC_bpq _) fun _ => ?_
        exact preserves_commit_bpq pending b
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | messageEncrypt me stH cl pq =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pq) := by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt; onlyBobPq_tac
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | messageEncryptAbort me stH =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.TripleRatchet.messageEncryptAbort me stH) := by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; onlyBobPq_tac
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | messageDecrypt me stH mH pq spqr =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.TripleRatchet.messageDecrypt me stH mH pq spqr) := by
      unfold DY.Libsignal.TripleRatchet.messageDecrypt
      refine Preserves.bind (Preserves.getLocalState_tr me stH) fun st => ?_
      refine Preserves.bind (Preserves.receiveSignalMsg mH) fun msg => ?_
      refine Preserves.bind (preserves_decryptInMemory_bpq st msg pq spqr) fun pending => ?_
      refine Preserves.bind (preserves_logRatchet_bpq pending me) fun _ => ?_
      exact preserves_commit_bpq pending me (some stH)
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | messageDecryptSkipped me stH mH sk pq spqr =>
    have hact : Preserves (OnlyBobPq r)
        (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH mH sk pq spqr) := by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped; onlyBobPq_tac
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    exact hact tr h
  | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _ | genPQPrekey _ _
  | genOneTimePrekey _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
  | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
  | breakDH | breakKEM | invertDH _ | invertKEM _ =>
    rcases hcls with h1 | h1 <;> cases h1

private theorem onlyBobPq_runSteps_invisible {r : ProtocolSetup} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      OnlyBobPq r tr → OnlyBobPq r (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, _, hinv, h =>
    onlyBobPq_runSteps_invisible pre
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx))
      (onlyBobPq_step_invisible_or_party (.inl (hinv s List.mem_cons_self)) h)

private theorem onlyBobPq_of_runOnly_matchesEventsAt {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEvent} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss evs vis →
      (∀ e ∈ evs, ∃ rev, e = .run rev) →
      OnlyBobPq r tr →
      OnlyBobPq r (runSteps ss tr)
  | _, _, _, _, _, .nil hinv, _, h => onlyBobPq_runSteps_invisible _ hinv h
  | _, _, _, _, _, .run1 hinv hrm hrest, hrun, h => by
    rw [runSteps_append, runSteps]
    have hpre := onlyBobPq_runSteps_invisible _ hinv h
    have hs := onlyBobPq_step_invisible_or_party (.inr hrm.1) hpre
    exact onlyBobPq_of_runOnly_matchesEventsAt hrest
      (fun e he => hrun e (List.mem_cons_of_mem _ he)) hs
  | _, _, _, _, _, .run0 hinv _ hrest, hrun, h => by
    rw [runSteps_append]
    exact onlyBobPq_of_runOnly_matchesEventsAt hrest
      (fun e he => hrun e (List.mem_cons_of_mem _ he))
      (onlyBobPq_runSteps_invisible _ hinv h)
  | _, _, _, _, _, .env (ev := ev) .., hrun, _ => by
    obtain ⟨_, hcontra⟩ := hrun (.env ev) List.mem_cons_self
    cases hcontra

/-! ## 3. `NoThreatOrAliceDoneExcept`, Call 0 Entropy Pin, and Call 3 `bobStart` Key Evaluation -/

private def NoThreatOrAliceDoneExcept (d0 : Option Nat) (tr : ExecTrace) : Prop :=
  (∀ i p ik, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedIK p ik)) ∧
  (∀ i b spk, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedSPK b spk)) ∧
  (∀ i, tr.getEventAt PQXDHEvent i ≠ some .BrokenDH) ∧
  (∀ i a b ik1 ik2 spk pq opk ek ct keys,
    tr.getEventAt PQXDHEvent i = some (.AliceDone a b ik1 ik2 spk pq opk ek ct keys) →
    d0 = some i)

private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem getEventAt_eq_none_of_le (Ev : Type)
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) {i : Nat} (hi : tr.length ≤ i) :
    tr.getEventAt Ev i = none := by
  rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi]

private theorem noThreat_nil : NoThreatOrAliceDoneExcept none Trace.nil := by
  have hnone (i : Nat) : (Trace.nil : ExecTrace).getEventAt PQXDHEvent i = none :=
    getEventAt_eq_none_of_le PQXDHEvent Trace.nil
      (by rw [DY.Trace.length_eq_1]; omega)
  refine ⟨fun i _ _ => by rw [hnone]; rintro ⟨⟩,
          fun i _ _ => by rw [hnone]; rintro ⟨⟩,
          fun i => by rw [hnone]; rintro ⟨⟩,
          fun i _ _ _ _ _ _ _ _ _ _ h => by rw [hnone] at h; cases h⟩

private theorem noThreat_append_non {E : Type} [ExecTraceTypes.Has E]
    {d0 : Option Nat} {tr : ExecTrace} (h : NoThreatOrAliceDoneExcept d0 tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQEvEntry) = none) :
    NoThreatOrAliceDoneExcept d0 (tr.append e) := by
  refine ⟨fun i p ik => ?_, fun i b spk => ?_, fun i => ?_,
          fun i a b ik1 ik2 spk pq opk ek ct keys hget => ?_⟩
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.1 i p ik
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.1 i b spk
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.2.1 i
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i] at hget
    exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hget

private theorem noThreat_append_pqEv {d0 : Option Nat} {tr : ExecTrace}
    (h : NoThreatOrAliceDoneExcept d0 tr) (ev : PQXDHEvent)
    (hncik : ∀ p ik, ev ≠ .CompromisedIK p ik)
    (hncspk : ∀ b spk, ev ≠ .CompromisedSPK b spk)
    (hnbdh : ev ≠ .BrokenDH)
    (hnad : ∀ a b ik1 ik2 spk pq opk ek ct keys,
      ev ≠ .AliceDone a b ik1 ik2 spk pq opk ek ct keys) :
    NoThreatOrAliceDoneExcept d0 (tr.append (PQEvE ev)) := by
  have unpack_ev : ∀ {i : Nat} {ev' : PQXDHEvent},
      (tr.append (PQEvE ev)).getEventAt PQXDHEvent i = some ev' →
      tr.getEventAt PQXDHEvent i = some ev' ∨ ev = ev' := by
    intro i ev' hget
    simp only [DY.Trace.getEventAt_eq_1] at hget ⊢
    rcases hat : ((tr.append (PQEvE ev)).at? i : Option PQEvEntry) with _ | ⟨⟨x⟩⟩
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hx; subst hx
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · rw [hat0]; exact Or.inl rfl
      · simp only [PQEvE, proj_inj_eq, Option.some.injEq] at hproj
        injection hproj with hev; exact Or.inr hev
  refine ⟨fun i p ik hg => ?_, fun i b spk hg => ?_, fun i hg => ?_,
          fun i a b ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases unpack_ev hg with hg0 | heq
    · exact h.1 i p ik hg0
    · exact hncik p ik heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.1 i b spk hg0
    · exact hncspk b spk heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.2.1 i hg0
    · exact hnbdh heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hg0
    · exact False.elim (hnad a b ik1 ik2 spk pq opk ek ct keys heq)

private theorem noThreat_t4 : NoThreatOrAliceDoneExcept none t4 := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_eq
  rw [ht4]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht3]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht2]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non ?_ _ rfl
  rw [ht1]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  exact noThreat_append_non noThreat_nil _ rfl

private theorem noThreat_runSteps_network {d0 : Option Nat} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      NoThreatOrAliceDoneExcept d0 tr → NoThreatOrAliceDoneExcept d0 (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨m, rfl⟩ := hnet s List.mem_cons_self
    have hm : NoThreatOrAliceDoneExcept d0 ((Step.network m).next tr) := by
      rw [next_network]; exact noThreat_append_non h (NetE m) rfl
    exact noThreat_runSteps_network pre (fun x hx => hnet x (List.mem_cons_of_mem _ hx)) hm

private theorem noThreat_iniAliceStartTr {tr : ExecTrace} {a b : Participant}
    {o : AliceHandshakeOut} (h0 : NoThreatOrAliceDoneExcept none tr) :
    NoThreatOrAliceDoneExcept (some (tr.length + 5)) (iniAliceStartTr tr a b o) := by
  have hle : tr ≤ iniAliceStartTr tr a b o := by
    unfold iniAliceStartTr; dsimp only
    iterate 8 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := getEventAt_pq_iniAliceStartTr tr a b o
  have hcase : ∀ {i : Nat} {ev : PQXDHEvent},
      (iniAliceStartTr tr a b o).getEventAt PQXDHEvent i = some ev →
      tr.getEventAt PQXDHEvent i = some ev ∨
        (i = tr.length + 5 ∧
          ev = .AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) := by
    intro i ev hget
    by_cases hlt : i < tr.length
    · rw [bks_getEventAt_of_le PQXDHEvent hle hlt] at hget; exact Or.inl hget
    · by_cases hgt : tr.length + 9 ≤ i
      · have hlen : (iniAliceStartTr tr a b o).length = tr.length + 9 := by
          dsimp only [iniAliceStartTr]; simp only [append_len]
        rw [getEventAt_eq_none_of_le PQXDHEvent _ (by omega)] at hget; cases hget
      · have hi : i = tr.length + 0 ∨ i = tr.length + 1 ∨ i = tr.length + 2 ∨
            i = tr.length + 3 ∨ i = tr.length + 4 ∨ i = tr.length + 5 ∨
            i = tr.length + 6 ∨ i = tr.length + 7 ∨ i = tr.length + 8 := by omega
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hp0] at hget; cases hget
        · rw [hp1] at hget; cases hget
        · rw [hp2] at hget; cases hget
        · rw [hp3] at hget; cases hget
        · rw [hp4] at hget; cases hget
        · rw [hp5] at hget; injection hget with hev; exact Or.inr ⟨rfl, hev.symm⟩
        · rw [hp6] at hget; cases hget
        · rw [hp7] at hget; cases hget
        · rw [hp8] at hget; cases hget
  refine ⟨fun i p ik hg => ?_, fun i b' spk hg => ?_, fun i hg => ?_,
          fun i a' b' ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.1 i p ik hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.2.1 i b' spk hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.2.2.1 i hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨hi, _⟩
    · have := h0.2.2.2 i a' b' ik1 ik2 spk pq opk ek ct keys hg0; cases this
    · exact congrArg some hi.symm

private theorem noThreat_messageEncrypt {d0 : Option Nat} {tr : ExecTrace}
    {me : Participant} {stateIdx cl pq : Nat}
    (h0 : NoThreatOrAliceDoneExcept d0 tr) :
    NoThreatOrAliceDoneExcept d0 ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
  have hact : Preserves (NoThreatOrAliceDoneExcept d0)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) := by
    have hlogTR : ∀ ev : TREvent,
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.ProtocolEvent.logEvent ev) :=
      fun ev t h => by rw [logEvent_snd_eq]; exact noThreat_append_non h (TREvE ev) rfl
    have hstoreTR : ∀ p (st : TRState),
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.PersistentLocalState.storeLocalState p st) :=
      fun p st t h => by rw [storeLocalState_tr_snd_eq]; exact noThreat_append_non h (TRStE p st) rfl
    have hgen : ∀ n, Preserves (NoThreatOrAliceDoneExcept d0) (DY.Random.genRand n : Traceful DY.Bytes) :=
      fun n t h => (Runs.genRand t n).2.symm ▸ noThreat_append_non h (RndE n) rfl
    have hsend : ∀ m, Preserves (NoThreatOrAliceDoneExcept d0) (DY.Network.sendMessage m) :=
      fun m t h => (Runs.sendMessage t m).2.symm ▸ noThreat_append_non h (NetE m) rfl
    have hlmk : ∀ s dir seed pqSalt n r par st,
        Preserves (NoThreatOrAliceDoneExcept d0)
          (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n r par st) :=
      fun _ _ _ _ _ _ _ st => Preserves.bind (hlogTR _) fun _ => hstoreTR me st
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    dsimp only at *
    repeat (first
      | with_reducible apply Preserves.bind
      | with_reducible apply hgen
      | with_reducible apply hsend
      | with_reducible apply hlogTR
      | with_reducible apply Preserves.getLocalState_tr
      | with_reducible apply Preserves.receiveMessage
      | with_reducible apply Preserves.guardP
      | with_reducible apply hlmk
      | with_reducible intro)
  dsimp only [Step.next, Step.toInput]
  erw [stepIn_next]; exact hact tr h0

private theorem noThreat_and_bobDone_bobStartTr_cnt1 {d0 : Option Nat} {tr : ExecTrace}
    {b a : Participant} {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg}
    {c' : RecvChain} {spqr' key seed pqSalt m : DY.Bytes}
    (h0 : NoThreatOrAliceDoneExcept d0 tr)
    (hopk : o.opk = none) (hcnt : msg.counter.toNat = 1) :
    let tr' := bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    NoThreatOrAliceDoneExcept d0 tr' ∧
    tr'.EventLoggedAt
      (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
      (tr.length + 2) := by
  have hpre : NoThreatOrAliceDoneExcept d0 (bobStartPreSkipTr tr b a o msg key) ∧
      (bobStartPreSkipTr tr b a o msg key).EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
    unfold bobStartPreSkipTr; dsimp only
    rw [hopk]; dsimp only
    set t_send := (tr.append (RndE 32)).append (NetE key)
    have hlen_send : t_send.length = tr.length + 2 := by
      simp only [t_send, append_len]
    set t_done := t_send.append
      (PQEvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys))
    have hnt_send : NoThreatOrAliceDoneExcept d0 t_send :=
      noThreat_append_non (noThreat_append_non h0 _ rfl) _ rfl
    have hnt_done : NoThreatOrAliceDoneExcept d0 t_done :=
      noThreat_append_pqEv hnt_send _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
        (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
    have hat_done : t_done.EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
      rw [← hlen_send]
      exact eventLoggedAt_here t_send _
    refine ⟨?_,
      eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))) hat_done⟩
    apply noThreat_append_non _ _ rfl
    apply noThreat_append_non _ _ rfl
    exact noThreat_append_non hnt_done _ rfl
  unfold bobStartTr; dsimp only
  have hskip1 : msg.counter.toNat - (bobRatchetedChain o.keys msg.ratchetKey o.spkSk).index.toNat = 1 := by
    rw [hcnt]; rfl
  rw [hskip1]
  dsimp only [DY.Libsignal.TripleRatchet.logSkippedKeys]
  rw [run_bind_snd, (logEvent_tr_run _ _).1, (logEvent_tr_run _ _).2]
  dsimp only
  rw [DY.Traceful.run_pure]
  refine ⟨?_,
    eventLoggedAt_mono
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))
      hpre.2⟩
  apply noThreat_append_non _ _ rfl
  apply noThreat_append_non _ _ rfl
  apply noThreat_append_non _ _ rfl
  exact noThreat_append_non hpre.1 _ rfl

private theorem forall₂_append_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    xs.take ys₁.length ++ xs.drop ys₁.length = xs ∧
    List.Forall₂ R (xs.take ys₁.length) ys₁ ∧
    List.Forall₂ R (xs.drop ys₁.length) ys₂ := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  induction ys₁ generalizing xs with
  | nil => exact ⟨.nil, by simpa using h⟩
  | cons y ys₁ ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases h with
      | cons hx hxs =>
        obtain ⟨h1, h2⟩ := ih hxs
        exact ⟨.cons hx h1, h2⟩

private theorem flatten_len_of_all_4 :
    ∀ {xs : List HwBytes}, (∀ x ∈ xs, x.length = 4) → xs.flatten.length = 4 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := flatten_len_of_all_4 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hx, hxs]; omega

private theorem flatten_drop_4mul_head? {xs : List HwBytes}
    (h4 : ∀ x ∈ xs, x.length = 4) :
    ∀ {j : Nat} (hj : j < xs.length), (xs.flatten.drop (4 * j)).head? = xs[j].head? := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    have hx4 : x.length = 4 := h4 x List.mem_cons_self
    have hxs4 : ∀ y ∈ xs, y.length = 4 := fun y hy => h4 y (List.mem_cons_of_mem _ hy)
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      cases x with | nil => simp at hx4 | cons _ _ => rfl
    | succ j' =>
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 4 * (j' + 1) = x.length + 4 * j' by omega,
          List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
          List.nil_append, Nat.add_sub_cancel_left]
      exact ih hxs4 hj'

private theorem ev0CoinsLit_kyber_checks :
    (decide (ev0CoinsLit.length = 192) &&
     decide ((dagBytes 69).length = 32) &&
     ((List.range 32).all fun j =>
       (ev0CoinsLit.drop (32 + 4 * j)).head? == (dagBytes 69)[j]?)) = true := by
  decide +kernel

private theorem ev0_kyberEnt_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} {ts0 : Nat} {anc : Option Nat}
    (hgwf : GhostWF g visAll)
    (hsub : ∀ w ∈ (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]), w ∈ visAll)
    (hdr : DrawsMatch interp r S g
      (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }])
      ev0.coins) :
    gamma interp S g (randTerm (ts0 + 1) 32) = dagBytes 69 := by
  have hc_chk := ev0CoinsLit_kyber_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_chk
  obtain ⟨⟨hc_len192, _⟩, hc_idx⟩ := hc_chk
  rw [ev0_coins_eq_lit] at hdr
  obtain ⟨pieces, _, hpref, hrel⟩ := hdr
  simp only [List.cons_append] at hrel hsub
  cases pieces with
  | nil => cases hrel
  | cons p0 ps1 =>
    cases hrel with
    | cons h0 hrel1 =>
      have hp0_eq : gamma interp S g (randTerm ts0 32) = p0 := by simpa [rngEntry] using h0.2
      have hp0_len : p0.length = 32 := by
        have hmem0 : rngEntry (randTerm ts0 32) ∈ visAll := hsub _ List.mem_cons_self
        have hsig := hgwf.1 _ hmem0 rfl ts0 32 (by decide) (by simp [rngEntry])
        rw [← hp0_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
      obtain ⟨hps1_split, hrel_kem, hrel_last⟩ := forall₂_append_inv hrel1
      have hkem_len : (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = 32 := by
        simp [kyberCoinEntries]
      set ps_kem := ps1.take 32
      have hps_kem_eq : ps1.take (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = ps_kem := by
        rw [hkem_len]
      rw [hps_kem_eq] at hrel_kem hps1_split
      rw [hkem_len] at hrel_last hps1_split
      cases hdrop : ps1.drop 32 with
      | nil => rw [hdrop] at hrel_last; cases hrel_last
      | cons p33 ps_rem =>
        rw [hdrop] at hrel_last hps1_split
        cases hrel_last with
        | cons hlast hrem =>
          cases ps_rem with
          | cons _ _ => cases hrem
          | nil =>
            have hp33_eq : gamma interp S g (randTerm (ts0 + 2) 32) = p33 := by
              simpa [rngEntry] using hlast.2
            have hp33_len : p33.length = 32 := by
              have hmem33 : { rngEntry (randTerm (ts0 + 2) 32) with anchor := anc } ∈ visAll :=
                hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
              have hsig := hgwf.1 _ hmem33 rfl (ts0 + 2) 32 (by decide) (by simp [rngEntry])
              rw [← hp33_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
            have hps_kem_len : ps_kem.length = 32 := hrel_kem.length_eq.trans hkem_len
            have hkem_item : ∀ (j : Nat) (hj : j < 32),
                (ps_kem[j]'(by omega)).length = 4 ∧
                (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 ∧
                (ps_kem[j]'(by omega)).head? =
                  (gamma interp S g (randTerm (ts0 + 1) 32))[j]? := by
              intro j hj
              have hget := (List.forall₂_iff_get.mp hrel_kem).2 j
                (by omega) (by rw [hkem_len]; exact hj)
              simp only [List.get_eq_getElem, kyberCoinEntries, List.getElem_map,
                List.getElem_range] at hget
              obtain ⟨_, hlen4, t, ht_eq, hlen32, hhead⟩ := hget
              simp only [List.cons.injEq, and_true] at ht_eq; subst ht_eq
              exact ⟨hlen4, hlen32, hhead⟩
            have hall4 : ∀ q ∈ ps_kem, q.length = 4 := by
              intro q hq; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
              exact (hkem_item j (by omega)).1
            have hflat_kem_len : ps_kem.flatten.length = 128 := by
              rw [flatten_len_of_all_4 hall4, hps_kem_len]
            have hflat_eq : (p0 :: ps1).flatten = p0 ++ (ps_kem.flatten ++ p33) := by
              rw [← hps1_split]; simp [List.flatten_cons, List.flatten_append]
            obtain ⟨tail_rem, hcoins_eq⟩ := hpref
            rw [hflat_eq] at hcoins_eq
            have htail_nil : tail_rem = [] := by
              have hlen := congrArg List.length hcoins_eq
              simp only [List.length_append, hp0_len, hflat_kem_len, hp33_len,
                hc_len192] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [htail_nil, List.append_nil] at hcoins_eq
            have hlen_e1 : (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 :=
              (hkem_item 0 (by decide)).2.1
            apply List.ext_getElem?; intro j
            by_cases hj : j < 32
            · have hhead_j := (hkem_item j hj).2.2
              have hdrop_kem := flatten_drop_4mul_head? hall4 (j := j) (by omega)
              have hcoins_drop : (ev0CoinsLit.drop (32 + 4 * j)).head? =
                  (ps_kem.flatten.drop (4 * j)).head? := by
                rw [← hcoins_eq, show 32 + 4 * j = p0.length + 4 * j by omega,
                    List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
                    List.nil_append, Nat.add_sub_cancel_left, List.drop_append]
                cases hdk : ps_kem.flatten.drop (4 * j) with
                | nil =>
                  have hlen_dk := congrArg List.length hdk
                  simp only [List.length_drop, List.length_nil, hflat_kem_len] at hlen_dk; omega
                | cons _ _ => rfl
              have he1_j := beq_iff_eq.mp (List.all_eq_true.mp hc_idx j (List.mem_range.mpr hj))
              rw [← hhead_j, ← hdrop_kem, ← hcoins_drop, he1_j]
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem drawsMatch_single_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll)
    (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma interp S g (randTerm ts 32) = coins.take 32 := by
  obtain ⟨pieces, _, hpref, hfa⟩ := hdr
  cases hfa with
  | @cons p _ ps _ hbm _ =>
    obtain ⟨_, hp_map⟩ := hbm
    dsimp only [rngEntry, List.map] at hp_map
    have hp_eq : gamma interp S g (randTerm ts 32) = p := List.singleton_inj.mp hp_map
    have hlen32 : (gamma interp S g (randTerm ts 32)).length = 32 := by
      unfold randTerm
      rw [gamma_rand]
      simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact hgwf.1 (rngEntry (randTerm ts 32)) hmem rfl ts 32 (by decide)
        (List.mem_singleton_self _)
    obtain ⟨suf, hsuf⟩ := hpref
    simp only [List.flatten_cons, List.append_assoc] at hsuf
    rw [← hsuf, ← hp_eq, List.take_left' hlen32]

private theorem recv_outputs_accept {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out))
    (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, hexit⟩ := hexit
  obtain ⟨peer, hcmd⟩ := hcmd
  unfold OutputsMatch at hout
  rw [hexit, hcmd] at hout
  obtain ⟨w_out, rfl, hk, _⟩ := hout
  exact ⟨w_out, rfl, hk.symm⟩

private theorem stOpt_opk_none_of_pkiUnchanged {tr : ExecTrace} {b : Participant}
    {opkIdx : Option Nat} {opk : Option DY.Bytes}
    (hpki : PkiUnchanged tr)
    (hopk : StOpt tr b opkIdx opk) :
    opkIdx = none ∧ opk = none := by
  cases opkIdx with
  | none =>
    cases opk with
    | none => exact ⟨rfl, rfl⟩
    | some _ => cases hopk
  | some idx =>
    cases opk with
    | none => cases hopk
    | some _ =>
      exfalso
      rcases pki_pin_st hpki hopk with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
      · injection h1 with hkind _; cases hkind
      · injection h2 with hkind _; cases hkind
      · injection h3 with hkind _; cases hkind
      · injection h4 with hkind _; cases hkind

private theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

private theorem reachable_runSteps_of_stepsWF :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      tr.Reachable reachability →
      StepsWF (pre ++ ss) tr →
      (runSteps pre tr).Reachable reachability ∧ StepsWF ss (runSteps pre tr)
  | [], _, _, hr, hwf => ⟨hr, hwf⟩
  | s :: pre, _, _, hr, ⟨hpre, _, hwf⟩ =>
    reachable_runSteps_of_stepsWF pre (.Step s.toInput hpre hr) hwf

private theorem matchesEventsAt_run_peel {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      (∀ w ∈ v, w ∈ visAll) ∧
      (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | @run0 _ _ _ _ _ _ _ _ hrej => exact False.elim (hnotRej hrej)
  | @run1 _ _ pre s ss' _ _ v vs hpre hrm hrest =>
    obtain ⟨hreach_pre, hpre_s, _, hwf'⟩ := reachable_runSteps_of_stepsWF pre hreach hwf
    exact ⟨pre, s, ss', v, vs, rfl,
      fun x hx => step_invisible_eq_network (hpre x hx),
      .Step s.toInput hpre_s hreach_pre,
      hwf', hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw),
      hrest⟩

private theorem setupTrace_eq_t4_of_names {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = t4 := by
  unfold setupTrace
  rw [ha, hb, hopk]
  exact Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

/-! ## 4. `BobLeakInv` & Exhaustive 7-Constructor `.env (.leak "bob" k)` Step Inversion -/

private theorem receiverKeyUsedB_true_of_loggedAt {tr : ExecTrace}
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {seed pqSalt : DY.Bytes}
    {n : UInt32} {rIdx par i : Nat}
    (h : tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n rIdx par) i) :
    receiverKeyUsedB tr s seed n rIdx = true := by
  have hat : (tr.at? i : Option TREntry) =
      some ⟨TREvent.MessageKey s .receiver seed pqSalt n rIdx par⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi : i < tr.length := by
    have := DY.Trace.at?_eq_some_implies_length_le (EntryT := TREntry) tr i
    rw [hat] at this; exact this
  unfold receiverKeyUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat]
  decide

private theorem eventLoggedAt_of_getEventAt_tr {tr : ExecTrace} {idx : Nat} {ev : TREvent}
    (h : tr.getEventAt TREvent idx = some ev) : tr.EventLoggedAt ev idx := by
  rw [DY.Trace.EventLoggedAt_eq_1]
  rw [DY.Trace.getEventAt_eq_1] at h
  rcases hat : (tr.at? idx : Option TREntry) with _ | ⟨⟨e⟩⟩ <;> rw [hat] at h
  · cases h
  · injection h with h; subst h; rfl

structure BobLeakInv (r : ProtocolSetup) (skIdx0 : Nat) (stB : TRState) (tr : ExecTrace) : Prop where
  onlyBobPq : OnlyBobPq r tr
  onlySk0 : ∀ idx s pk n seed rIdx src,
    tr.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src) → idx = skIdx0
  skUsed : ∀ s pk n seed rIdx src,
    tr.getEventAt TREvent skIdx0 = some (.SkippedKeyStored s pk n seed rIdx src) →
    ∃ pqSalt par ui, tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n rIdx par) ui
  uniqueCurr : ∀ idx st,
    ((DY.PersistentLocalState.getLocalState "bob" idx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr idx = true → st = stB

private theorem appendsOnlyExposure_append_net' (t : ExecTrace) (msg : DY.Bytes) :
    AppendsOnlyExposure t (t.append (NetE msg)) := by
  refine ⟨DY.Trace.append_le t (NetE msg), fun i h hi => ?_⟩
  have hlen : (t.append (NetE msg)).length = t.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have heq : i = t.length := by omega
  subst heq
  have hat : (t.append (NetE msg)).at t.length h = DY.TraceEntryHas.inj (NetE msg) := by
    simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
  rw [hat]
  exact ⟨rfl, fun _ he => by cases he⟩

private theorem skippedKeyStored_pullback_of_appendsOnlyExposure {t t' : ExecTrace}
    (hexp : AppendsOnlyExposure t t')
    {idx : Nat} {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk : DY.Bytes}
    {n : UInt32} {seed : DY.Bytes} {rIdx src : Nat}
    (hev : t'.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src)) :
    t.getEventAt TREvent idx = some (.SkippedKeyStored s pk n seed rIdx src) := by
  rw [DY.Trace.getEventAt_eq_1] at hev ⊢
  rcases hat' : (t'.at? idx : Option TREntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat'] at hev; cases hev
  · rw [hat'] at hev; injection hev with hev_eq; subst hev_eq
    by_cases hi : idx < t.length
    · have hi' : idx < t'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le t t' hexp.1)
      have hat₀ : (t.at? idx : Option TREntry) = some ⟨.SkippedKeyStored s pk n seed rIdx src⟩ := by
        simp only [DY.Trace.at?, hi, hi', ↓reduceDIte] at hat' ⊢
        rwa [DY.Trace.at_le t t' idx hi hexp.1]
      rw [hat₀]
    · by_cases hi' : idx < t'.length
      · simp only [DY.Trace.at?, hi', ↓reduceDIte] at hat'
        exact False.elim ((hexp.2 idx hi' (Nat.le_of_not_lt hi)).2 _ hat')
      · simp [DY.Trace.at?, hi'] at hat'

private theorem bobLeakInv_of_appendsOnlyExposure {r : ProtocolSetup} {skIdx0 : Nat}
    {stB : TRState} {t t' : ExecTrace}
    (hpq : OnlyBobPq r t')
    (hexp : AppendsOnlyExposure t t')
    (hinv : BobLeakInv r skIdx0 stB t) :
    BobLeakInv r skIdx0 stB t' where
  onlyBobPq := hpq
  onlySk0 idx s pk n seed rIdx src hev :=
    hinv.onlySk0 idx s pk n seed rIdx src (skippedKeyStored_pullback_of_appendsOnlyExposure hexp hev)
  skUsed s pk n seed rIdx src hev :=
    let ⟨pqSalt, par, ui, hui⟩ :=
      hinv.skUsed s pk n seed rIdx src (skippedKeyStored_pullback_of_appendsOnlyExposure hexp hev)
    ⟨pqSalt, par, ui, eventLoggedAt_mono hexp.1 hui⟩
  uniqueCurr idx st hget hcur := by
    rw [getLocalState_fst_of_appendsOnlyExposure hexp] at hget
    rw [isCurrentSnapshot_of_appendsOnlyExposure hexp] at hcur
    exact hinv.uniqueCurr idx st hget hcur

private theorem bobLeakInv_runSteps_invisible {r : ProtocolSetup} {skIdx0 : Nat} {stB : TRState} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      BobLeakInv r skIdx0 stB tr → BobLeakInv r skIdx0 stB (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hpre, h => by
    have hcls := hpre s List.mem_cons_self
    cases s <;> simp only [Step.cls, reduceCtorEq] at hcls
    rename_i msg
    have hstep : BobLeakInv r skIdx0 stB ((Step.network msg).next tr) := by
      rw [next_network]
      exact bobLeakInv_of_appendsOnlyExposure
        (onlyBobPq_append_other h.onlyBobPq (NetE msg) rfl)
        (appendsOnlyExposure_append_net' tr msg) h
    exact bobLeakInv_runSteps_invisible pre
      (fun x hx => hpre x (List.mem_cons_of_mem _ hx)) hstep

private theorem bobLeakInv_exposeSpqr {r : ProtocolSetup} {skIdx0 stateIdx : Nat}
    {stB : TRState} {tr : ExecTrace} (hinv : BobLeakInv r skIdx0 stB tr) :
    BobLeakInv r skIdx0 stB ((Step.exposeSpqr "bob" stateIdx).next tr) := by
  rw [step_next_exposeSpqr]
  have hpq : OnlyBobPq r ((DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx).run tr).2.val := by
    have hact : Preserves (OnlyBobPq r) (DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx) := by
      unfold DY.Libsignal.TripleRatchet.exposeSpqr; onlyBobPq_tac
    exact hact tr hinv.onlyBobPq
  exact bobLeakInv_of_appendsOnlyExposure hpq
    (exposeSpqr_appendsOnlyExposure "bob" stateIdx tr) hinv

private theorem exposures_refl' (tr : ExecTrace) : exposures tr tr = [] := by
  simp [exposures, DY.Libsignal.Composed.Refinement.newIndices]

private theorem stepView_leak_eq_exposures' {s : Step} (hleak : s.IsLeak) (tr : ExecTrace) :
    stepView s tr false = exposures tr (s.next tr) := by
  cases s <;> cases hleak <;> (unfold stepView; dsimp only; split <;> rfl)

private theorem getKey_bob_snd {tr : ExecTrace} (stateIdx : Nat) (kind : KeyKind) :
    ((DY.Libsignal.PQXDH.getKey "bob" stateIdx kind).run tr).2.val = tr := by
  have hact : Preserves (fun t => t = tr) (DY.Libsignal.PQXDH.getKey "bob" stateIdx kind) :=
    Preserves.bind (Preserves.getLocalState_pq "bob" stateIdx) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  exact hact tr rfl

private theorem bob_leak_forces_spqr {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {skIdx0 : Nat} {stB : TRState}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {k : HwBytes} {evs : List CliEvent} {vis : List VisEntry}
    (hinv : BobLeakInv r skIdx0 stB tr)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.env (.leak "bob" k) :: evs) vis)
    (hgs : GhostAndSemMatchSetup interp r S g)
    (halice : r.alice = "alice") (hbob : r.bob = "bob")
    (hIkB : k ≠ secretBytes r 1)
    (hSpkB : k ≠ secretBytes r 2)
    (hPqB : k ≠ r.kyberSecB)
    (hRk : k ≠ gamma interp S g stB.rk ∧ k ≠ clamp (gamma interp S g stB.rk))
    (hDhs : k ≠ gamma interp S g stB.dhs ∧ k ≠ clamp (gamma interp S g stB.dhs))
    (hCks : k ≠ gamma interp S g stB.cks ∧ k ≠ clamp (gamma interp S g stB.cks))
    (hCkr : ∀ c ∈ stB.recv,
      k ≠ gamma interp S g c.chainKey ∧ k ≠ clamp (gamma interp S g c.chainKey)) :
    (k = gamma interp S g stB.spqr ∨ k = clamp (gamma interp S g stB.spqr)) ∧
    ∃ tr' ss' vs',
      BobLeakInv r skIdx0 stB tr' ∧
      StepsWF ss' tr' ∧
      MatchesEventsAt interp r S g initIds tr' ss' evs vs' := by
  have hne_ab : r.alice ≠ r.bob := by rw [halice, hbob]; decide
  cases hm with
  | @env _ _ pre s ss' _ _ v vs' hpre_inv hem hrest =>
    have hwf5 := stepsWF_append_right pre hwf
    obtain ⟨_, hloc, hwf_after⟩ := hwf5
    set tr₅ := runSteps pre tr
    have hinv5 : BobLeakInv r skIdx0 stB tr₅ := bobLeakInv_runSteps_invisible pre hpre_inv hinv
    obtain ⟨_, hleak, hparty, hvis_eq, w, hw_single, hbm⟩ := hem
    rw [stepView_leak_eq_exposures' hleak tr₅] at hvis_eq
    have hexp_eq : exposures tr₅ (s.next tr₅) = [w] := hvis_eq.symm.trans hw_single
    cases s with
    | compromiseIK p stateIdx =>
      have hp : p = "bob" := hparty p rfl; subst hp
      have hnext_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseIK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, hat]
        have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hmove_next : (Move.compromiseIK "bob" stateIdx).next tr₅ =
                (Step.compromiseIK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [Move.next, Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis (m := .compromiseIK "bob" stateIdx) (pq := false) rfl hat rfl
            unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm; dsimp only [List.map] at hbm
            have hk_eq : gamma interp S g (setupSecret r 1) = k := List.singleton_inj.mp hbm.2
            rw [(gamma_setupSecret interp r S g hgs hne_ab).2.1] at hk_eq
            exact absurd hk_eq.symm hIkB
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, hat]; simp [hp']
          have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
    | compromiseSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, hat]
        have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
          · have hmove_next : (Move.compromiseSPK "bob" stateIdx).next tr₅ =
                (Step.compromiseSPK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [Move.next, Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis (m := .compromiseSPK "bob" stateIdx) (pq := false) rfl hat rfl
            unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm; dsimp only [List.map] at hbm
            have hk_eq : gamma interp S g (setupSecret r 2) = k := List.singleton_inj.mp hbm.2
            rw [(gamma_setupSecret interp r S g hgs hne_ab).2.2.1] at hk_eq
            exact absurd hk_eq.symm hSpkB
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, hat]; simp [hp']
          have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
    | compromisePQSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromisePQSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, hat]
        have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              dsimp only [↓reduceIte]; unfold _root_.guard
              simp [DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
          · have hmove_next : (Move.compromisePQSPK "bob" stateIdx).next tr₅ =
                (Step.compromisePQSPK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [Move.next, Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis (m := .compromisePQSPK "bob" stateIdx) (pq := true) rfl hat rfl
            unfold Move.vis at hvis_c; dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm; dsimp only [↓reduceIte] at hbm
            exact absurd hbm.2 hPqB
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, hat]; simp [hp']
          have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
    | compromiseOPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .oneTimePrekey).run tr₅).1 = none := by
        unfold DY.Libsignal.PQXDH.getKey
        rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd]
        rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
        · rfl
        · by_cases hp' : p' = "bob"
          · subst hp'
            dsimp only [↓reduceIte]
            rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl <;>
              (unfold _root_.guard; simp [DY.Traceful.run_bind, DY.Traceful.run_failure])
          · simp [hp']
      have hnext_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseOPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability ("bob", stateIdx) tr₅
      have htr_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ = tr₅ := by
        rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseOPK
        rw [run_bind_snd, hnone, getKey_bob_snd]
      rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
    | exposeSkipped skIdx =>
      dsimp only [Step.LocalOk] at hloc
      unfold isSkippedChainCurrent at hloc
      rcases hev : tr₅.getEventAt TREvent skIdx with _ | ev
      · rw [hev] at hloc; cases hloc
      · rw [hev] at hloc
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          have hskEq := hinv5.onlySk0 skIdx s pk n seed rIdx src hev
          subst hskEq
          obtain ⟨pqSalt, par, ui, hui⟩ := hinv5.skUsed s pk n seed rIdx src hev
          have hUsedTrue : receiverKeyUsedB tr₅ s seed n rIdx = true :=
            receiverKeyUsedB_true_of_loggedAt hui
          have hnext_eq : (Step.exposeSkipped skIdx).next tr₅ =
              ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr₅).2.val :=
            stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr₅
          have htr_eq : (Step.exposeSkipped skIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]
            unfold DY.Libsignal.TripleRatchet.exposeSkipped
            rw [DY.Trace.getEventAt_eq_1] at hev
            simp only [Traceful.run_bind, DY.getEntry_eq_1, Traceful.run_mk]
            rcases hat_sk : (tr₅.at? skIdx : Option TREntry) with _ | ⟨⟨ev_sk⟩⟩
            · rfl
            · rw [hat_sk] at hev; injection hev with hev'; subst hev'
              simp only [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_bind,
                Traceful.run_mk, hUsedTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
        | _ => cases hloc
    | exposeKey me stateIdx kc =>
      have hme : me = "bob" := hparty me rfl; subst hme
      dsimp only [Step.LocalOk] at hloc
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeKey "bob" stateIdx kc).next tr₅ = tr₅ := by
          rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueCurr stateIdx st hget hloc
        subst st
        have hmove_eq : exposures tr₅ ((Step.exposeKey "bob" stateIdx kc).next tr₅) =
            Move.vis (.exposeKey "bob" stateIdx kc) tr₅ := by
          unfold Move.vis; rw [List.nil_append, exposeKey_next_eq, step_next_exposeKey]
        cases kc with
        | rk =>
          rw [hmove_eq, visOf_exposeKey_rk hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hRk.1 h; exact hRk.2 h)
        | dhs =>
          rw [hmove_eq, visOf_exposeKey_dhs hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hDhs.1 h; exact hDhs.2 h)
        | cks =>
          rw [hmove_eq, visOf_exposeKey_cks hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hCks.1 h; exact hCks.2 h)
        | ckr pk =>
          rcases hf : findRecvChain stB.recv pk with _ | c
          · have htr_eq : (Step.exposeKey "bob" stateIdx (.ckr pk)).next tr₅ = tr₅ := by
              rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
              rw [run_bind_snd, hget, getLocalState_snd]
              simp [hf, DY.Traceful.run_failure]
            rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
          · have hc_mem : c ∈ stB.recv := List.mem_of_find?_eq_some hf
            rw [hmove_eq, visOf_exposeKey_ckr hget hf] at hexp_eq
            cases List.singleton_inj.mp hexp_eq.symm
            obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
            cases List.singleton_inj.mp ht_eq.symm
            exact absurd hkb (by rintro (h | h); exact (hCkr c hc_mem).1 h; exact (hCkr c hc_mem).2 h)
    | exposeSpqr me stateIdx =>
      have hme : me = "bob" := hparty me rfl; subst hme
      dsimp only [Step.LocalOk] at hloc
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeSpqr "bob" stateIdx).next tr₅ = tr₅ := by
          rw [step_next_exposeSpqr]; unfold DY.Libsignal.TripleRatchet.exposeSpqr
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl'] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueCurr stateIdx st hget hloc
        subst st
        have hmove_eq : exposures tr₅ ((Step.exposeSpqr "bob" stateIdx).next tr₅) =
            Move.vis (.exposeSpqr "bob" stateIdx) tr₅ := by
          unfold Move.vis; rw [List.nil_append, exposeSpqr_next_eq, step_next_exposeSpqr]
        rw [hmove_eq, visOf_exposeSpqr hget] at hexp_eq
        cases List.singleton_inj.mp hexp_eq.symm
        obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
        cases List.singleton_inj.mp ht_eq.symm
        exact ⟨hkb, _, ss', vs', bobLeakInv_exposeSpqr hinv5, hwf_after, hrest⟩
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _
    | messageEncrypt _ _ _ _ | messageEncryptAbort _ _ | messageDecrypt _ _ _ _ _
    | messageDecryptSkipped _ _ _ _ _ _ | breakDH | breakKEM | invertDH _ | invertKEM _ =>
      cases hleak

/-! ## 5. Calls `0..4` Prefix Invariant & Whole-Trace `not_explains_trace_real` -/

private theorem ne_and_ne_clamp_of_len' {k y : HwBytes}
    (hk : k.length ≠ 32) (hy : y.length = 32) :
    k ≠ y ∧ k ≠ clamp y :=
  ⟨fun h => hk (h ▸ hy), fun h => hk ((congrArg List.length h).trans ((clamp_length y).trans hy))⟩

private theorem bob_pin_current_snapshot_here {tr : ExecTrace} {idxP stateIdx : Nat}
    {stP st : TRState}
    (hatP : (tr.at? idxP : Option TRStEntry) = some ⟨⟨"bob", stP⟩⟩)
    (hmaxP : ∀ j s, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"bob", s⟩⟩)
    (hrole : ∀ i s, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", s⟩⟩ → s.initiator = false)
    (hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st = stP := by
  have hat := bks_stored_of_getLocalState hst
  have hle : stateIdx ≤ idxP := by
    by_contra hgt; exact hmaxP stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxP
  · exfalso
    have hfalse := isCurrentSnapshot_false_of_later hat hatP hlt
      (by rw [hrole _ _ hatP, hrole _ _ hat])
    rw [hfalse] at hcur; cases hcur
  · have hidx : stateIdx = idxP := by omega
    subst hidx; rw [hatP] at hat; cases hat; rfl

private theorem stepsWF_append_left :
    ∀ (p q : List Step) (t : ExecTrace), StepsWF (p ++ q) t → StepsWF p t
  | [], _, _, _ => trivial
  | x :: p, q, t, ⟨hx, hlx, hw⟩ => ⟨hx, hlx, stepsWF_append_left p q (x.next t) hw⟩

private theorem bobState_runSteps_network {stB3 : TRState} :
    ∀ (ps : List Step) (t : ExecTrace),
      (∀ x ∈ ps, ∃ msg, x = .network msg) →
      (∀ idx st, (t.at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3) →
      ∀ idx st, ((runSteps ps t).at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3
  | [], _, _, h, idx, st, hat => h idx st hat
  | x :: ps, t, hn, h, idx, st, hat => by
    obtain ⟨m, rfl⟩ := hn x List.mem_cons_self
    refine bobState_runSteps_network ps ((Step.network m).next t)
      (fun y hy => hn y (List.mem_cons_of_mem _ hy)) ?_ idx st hat
    intro j s hj
    rw [next_network] at hj
    rcases at?_append_cases hj with ⟨_, hj0⟩ | ⟨_, hp⟩
    · exact h j s hj0
    · cases hp

private theorem prefix_bob_leak_inv {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss₁ : List Step} {vis₁ : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup iw r)
    (hex₁ : Explains iw.1 r S g ss₁ vis₁ [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    let interp := iw.1
    ∃ (skIdx0 : Nat) (stB4 : TRState) (c1 : RecvChain),
      BobLeakInv r skIdx0 stB4 (runTrace r ss₁) ∧
      gamma interp S g stB4.rk = lit_rkB3 ∧
      gamma interp S g stB4.dhs = dagBytes 127 ∧
      gamma interp S g stB4.cks = lit_cksB3 ∧
      stB4.recv = [c1] ∧
      gamma interp S g c1.chainKey = lit_stA2Cks := by
  set interp := iw.1
  obtain ⟨hCompat, hgwf, hmrwf, hm0⟩ := hex₁
  have ⟨⟨⟨hwf, hopk, _, _, _, _, haliceId_r, hbobId_r, hspk_r, _, hpqpk_r, _, hkyb_r,
          hEq, _, _⟩, hc, hReal⟩, _, halice, hbob⟩ := hf
  have hNe : r.alice ≠ r.bob := hwf.1
  have hpk_bytes : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hpqpk_r
  have hsk_bytes : r.kyberSecB = setup.kyberSec := hkyb_r
  have hsk_comp : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hkyb_r]; exact setup_kyberSk_eq_compKyberSk
  have hk_lens := n20_key_lengths
  have htr_setup := setupTrace_eq_t4_of_names halice hbob hopk
  have hOnlyPq_all : OnlyBobPq r (runTrace r ss₁) :=
    onlyBobPq_of_runOnly_matchesEventsAt hm0
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
      (onlyBobPq_setupTrace halice hbob hopk)
  -- Peel Call 0 (`ev0`)
  obtain ⟨pre0, s0, ss_after0, v0, vs0, hss0, hnet0, hreach1, hwf1, hrm0, hsub_v0, hsub0, hm1⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev0 hmrwf.2.1 hmrwf.2.2.1 hm0 (fun _ hw => hw)
  have hInv0 : ∀ x ∈ pre0, x.cls = .invisible := by
    intro x hx; obtain ⟨_, rfl⟩ := hnet0 x hx; rfl
  set tr0_pre := runSteps pre0 (setupTrace r)
  have hpki0_pre : PkiUnchanged tr0_pre :=
    pkiUnchanged_runSteps_network pre0 hnet0 (htr_setup ▸ pkiUnchanged_t4)
  have hnt0_pre : NoThreatOrAliceDoneExcept none tr0_pre :=
    noThreat_runSteps_network pre0 hnet0 (htr_setup ▸ noThreat_t4)
  have hnoBob0_pre : NoPartyState "bob" tr0_pre :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre0 _ hnet0)
      (noPartyState_setupTrace "bob" r)
  have hpki0 : PkiUnchanged (s0.next tr0_pre) := pkiUnchanged_step_party hrm0.1 hpki0_pre
  have hnoBob0 : NoPartyState "bob" (s0.next tr0_pre) :=
    noPartyState_of_noNew
      (noNewPartyState_step_other tr0_pre hrm0.1 (by rw [hrm0.2.1]; decide))
      hnoBob0_pre
  have hNoBob0_nb : NoBobBefore3 (s0.next tr0_pre) :=
    noBobBefore3_alice_step
      (.inl (step_of_init_alice hbob hrm0.2.1 (fun _ _ h => h ▸ hrm0.2.2.1) hrm0.2.2.2.1))
      (noBobBefore3_runSteps_invisible hInv0 (noBobBefore3_setupTrace r))
  have ⟨hnt0, he1_gam⟩ :
      NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s0.next tr0_pre) ∧
      gamma interp S g (randTerm (tr0_pre.length + 1) 32) = dagBytes 69 := by
    obtain ⟨_, hparty0, hfits0, hpeer0, hok0, _, hvis0_eq,
      inp0, drs0, outs0, hv0_split, _, hdr0, hout0, _, _⟩ := hrm0
    cases hs0 : s0 with
    | aliceStart a b idIdx regB bh =>
      rw [hs0] at hparty0 hpeer0 hok0 hvis0_eq
      have ha0 : a = "alice" := Option.some.inj hparty0; subst ha0
      have hb0 : b = "bob" := by simpa [Step.MatchesSetupPeer, hbob] using hpeer0
      subst hb0
      have hnext0_mv : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
          (Move.aliceStart "alice" "bob" idIdx regB bh 35).next tr0_pre := by
        rw [b5_aliceStart_next]
        dsimp only [Step.next, Step.toInput]
        erw [stepIn_next]
      obtain ⟨o0_ok, ho0_ok⟩ := aliceStart_ok_trOfOut hok0
      have hlen_o0 : (aliceStartTrOfOut tr0_pre "alice" "bob" o0_ok).length = tr0_pre.length + 9 :=
        length_iniAliceStartTr tr0_pre "alice" "bob" o0_ok
      rcases aliceStart_next_cases "alice" "bob" idIdx regB bh 35 tr0_pre with
        h0 | h1 | ⟨ik_a, ik_b, _, spk0, _, pqpk0, _, opk0, _,
          _, _, _, _, _, _, _, h3⟩
      · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
      · have := (append_len tr0_pre (RndE 32)).symm.trans
          ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
      · let o_gen := aliceOut tr0_pre ik_a ik_b spk0 pqpk0 opk0
        have htr0_next : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
            iniAliceStartTr tr0_pre "alice" "bob" o_gen :=
          hnext0_mv.trans h3
        have hout0_nil : outs0 = [] := by
          unfold OutputsMatch at hout0
          dsimp only [ev0] at hout0
          exact hout0
        rw [hout0_nil, List.append_nil] at hv0_split
        have hvis0_full : v0 =
            { kind := .recv,
              terms := received tr0_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
              layout := .bundle, anchor := none } ::
            rngEntry (randTerm tr0_pre.length 32) ::
            (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
              [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                   anchor := some (tr0_pre.length + 5) }]) := by
          rw [hvis0_eq]; unfold stepView
          simp only [hok0, ↓reduceIte, htr0_next]
          rw [show exposures tr0_pre (iniAliceStartTr tr0_pre "alice" "bob" o_gen) = [] from
            exposures_aliceStartTrOfOut tr0_pre "alice" "bob" o_gen, List.append_nil]
          exact aliceVis_iniAliceStartTr tr0_pre "alice" "bob" o_gen bh
        have hdrs0_eq : drs0 =
            rngEntry (randTerm tr0_pre.length 32) ::
            (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
              [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                   anchor := some (tr0_pre.length + 5) }]) :=
          (List.cons.inj (hv0_split.symm.trans hvis0_full)).2
        have hsub_drs0 : ∀ w ∈ drs0, w ∈ vis₁ :=
          fun w hw => hsub_v0 w (hv0_split ▸ List.mem_cons_of_mem _ hw)
        rw [hdrs0_eq] at hdr0 hsub_drs0
        rw [htr0_next]
        exact ⟨noThreat_iniAliceStartTr hnt0_pre, ev0_kyberEnt_pin hgwf hsub_drs0 hdr0⟩
    | _ => rw [hs0] at hfits0; cases hfits0
  -- Peel Call 1 (`ev1`)
  obtain ⟨pre1, s1, ss_after1, v1, vs1, hss1, hnet1, hreach2, hwf2, hrm1, _, hsub1, hm2⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev1 hreach1 hwf1 hm1 hsub0
  have hInv1 : ∀ x ∈ pre1, x.cls = .invisible := by
    intro x hx; obtain ⟨_, rfl⟩ := hnet1 x hx; rfl
  set tr1_pre := runSteps pre1 (s0.next tr0_pre)
  have hpki1 : PkiUnchanged (s1.next tr1_pre) :=
    pkiUnchanged_step_party hrm1.1 (pkiUnchanged_runSteps_network pre1 hnet1 hpki0)
  have hnoBob1 : NoPartyState "bob" (s1.next tr1_pre) :=
    noPartyState_of_noNew
      (noNewPartyState_step_other tr1_pre hrm1.1 (by rw [hrm1.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre1 _ hnet1) hnoBob0)
  have hNoBob1_nb : NoBobBefore3 (s1.next tr1_pre) :=
    noBobBefore3_alice_step (.inr (step_of_send_alice hrm1.2.1 hrm1.2.2.1))
      (noBobBefore3_runSteps_invisible hInv1 hNoBob0_nb)
  have hnt1 : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s1.next tr1_pre) := by
    have hnt1_pre := noThreat_runSteps_network pre1 hnet1 hnt0
    have hfits1 := hrm1.2.2.1; have hok1 := hrm1.2.2.2.2.1
    cases s1 with
    | messageEncrypt _ _ _ _ => exact noThreat_messageEncrypt hnt1_pre
    | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok1; cases hok1
    | _ => cases hfits1
  -- Peel Call 2 (`ev2`)
  obtain ⟨pre2, s2, ss_after2, v2, vs2, hss2, hnet2, hreach3, hwf3, hrm2, _, hsub2, hm3⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev2 hreach2 hwf2 hm2 hsub1
  have hInv2 : ∀ x ∈ pre2, x.cls = .invisible := by
    intro x hx; obtain ⟨_, rfl⟩ := hnet2 x hx; rfl
  set tr2_pre := runSteps pre2 (s1.next tr1_pre)
  have hpki2 : PkiUnchanged (s2.next tr2_pre) :=
    pkiUnchanged_step_party hrm2.1 (pkiUnchanged_runSteps_network pre2 hnet2 hpki1)
  have hnoBob2 : NoPartyState "bob" (s2.next tr2_pre) :=
    noPartyState_of_noNew
      (noNewPartyState_step_other tr2_pre hrm2.1 (by rw [hrm2.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre2 _ hnet2) hnoBob1)
  have hNoBob2_nb : NoBobBefore3 (s2.next tr2_pre) :=
    noBobBefore3_alice_step (.inr (step_of_send_alice hrm2.2.1 hrm2.2.2.1))
      (noBobBefore3_runSteps_invisible hInv2 hNoBob1_nb)
  have hnt2 : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s2.next tr2_pre) := by
    have hnt2_pre := noThreat_runSteps_network pre2 hnet2 hnt1
    have hfits2 := hrm2.2.2.1; have hok2 := hrm2.2.2.2.2.1
    cases s2 with
    | messageEncrypt _ _ _ _ => exact noThreat_messageEncrypt hnt2_pre
    | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok2; cases hok2
    | _ => cases hfits2
  -- Peel Call 3 (`ev3`)
  obtain ⟨pre3, s3, ss_after3, v3, vs3, hss3, hnet3, hreach4, hwf4, hrm3, hsub_v3, hsub3, hm4⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev3 hreach3 hwf3 hm3 hsub2
  have hInv3 : ∀ x ∈ pre3, x.cls = .invisible := by
    intro x hx; obtain ⟨_, rfl⟩ := hnet3 x hx; rfl
  have ⟨hreach3_pre, _⟩ := reachable_runSteps_of_stepsWF pre3 hreach3 (hss3 ▸ hwf3)
  set tr3_pre := runSteps pre3 (s2.next tr2_pre)
  have hpki3_pre : PkiUnchanged tr3_pre := pkiUnchanged_runSteps_network pre3 hnet3 hpki2
  have hnt3_pre : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) tr3_pre :=
    noThreat_runSteps_network pre3 hnet3 hnt2
  have hnoBob3_pre : NoPartyState "bob" tr3_pre :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre3 _ hnet3) hnoBob2
  have hNoBob3_nb : NoBobBefore3 tr3_pre := noBobBefore3_runSteps_invisible hInv3 hNoBob2_nb
  -- Analyze Call 3 (`s3 = bobStart`)
  have hrm3_orig := hrm3
  obtain ⟨_, hparty3, hfits3, hpeer3, hok3, hexit3, hvis3_eq,
    inp3, drs3, outs3, hv3_split, _, hdr3, hout3, hrf3, _⟩ := hrm3
  obtain ⟨w_out3, rfl, hw_accept3⟩ := recv_outputs_accept
    ⟨_, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3_exit_eq_ev2_input⟩ ⟨_, rfl⟩ hout3
  rcases step_of_recv_bob halice hparty3 hfits3 hpeer3 with
    ⟨kh, regA, mh, pqIdx, spqr, rfl⟩ |
    ⟨stateIdx, msgIdx, pq, spqr, rfl⟩ |
    ⟨stateIdx, msgIdx, sk, pq, spqr, rfl⟩
  rotate_left
  · exfalso
    rw [step_ok_decrypt] at hok3; unfold messageDecrypt at hok3; rw [run_bind_fst] at hok3
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr3_pre).1 with _ | st
    · rw [hst] at hok3; cases hok3
    · exact hnoBob3_pre stateIdx st (bks_stored_of_getLocalState hst)
  · exfalso
    rw [step_ok_decryptSkipped] at hok3; unfold messageDecryptSkipped at hok3
    rw [run_bind_fst] at hok3
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr3_pre).1 with _ | st
    · rw [hst] at hok3; cases hok3
    · exact hnoBob3_pre stateIdx st (bks_stored_of_getLocalState hst)
  · -- `s3 = .bobStart "bob" "alice" kh regA mh pqIdx spqr`
    obtain ⟨pre4, s4, ss5, v4, vs4, hss4, hnet4, _, hwf5, hrm4, _, _, hm_nil⟩ :=
      matchesEventsAt_run_peel no_runRejected_ev4 hreach4 hwf4 hm4 hsub3
    have hInv4 : ∀ x ∈ pre4, x.cls = .invisible := by
      intro x hx; obtain ⟨_, rfl⟩ := hnet4 x hx; rfl
    have hInv5 : ∀ x ∈ ss5, x.cls = .invisible := by
      cases hm_nil with | nil hp => exact hp
    obtain ⟨skIdx0, hPost3⟩ := bobStart_ev3_establishes_bobPostReal hreach3_pre hNoBob3_nb hrm3_orig
    have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr3_pre
    have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr3_pre (runWrapped ev3) =
        bobVis tr3_pre ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr3_pre)
          mh (bobOpkPk "bob" kh tr3_pre) ++
        exposures tr3_pre ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr3_pre) := by
      unfold stepView; rw [runWrapped_ev3]; simp only [hok3, ↓reduceIte]; rw [hnext_mv]
    have hpt_some : ∃ pt,
        receivedPlaintext tr3_pre
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr3_pre) = some pt := by
      rcases hpt : receivedPlaintext tr3_pre
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr3_pre) with _ | pt
      · exfalso
        have hw_mem : w_out3 ∈ v3 := by rw [hv3_split]; simp
        rw [hvis3_eq, hview, List.mem_append] at hw_mem
        rcases hw_mem with hw_bob | hw_exp
        · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
            List.mem_cons, List.mem_map] at hw_bob
          rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept3
        · have := exposures_kind_leak hw_exp
          rw [hw_accept3] at this; cases this
      · exact ⟨pt, rfl⟩
    obtain ⟨pt3, hpt3⟩ := hpt_some
    obtain ⟨w⟩ := rpkT_bobStart_inv hpt3
    have htr3_next : (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr3_pre =
        bobStartTr tr3_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m :=
      hnext_mv.trans (w.next_eq 0)
    have hrec_terms : received tr3_pre [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
        rpkT_getMessageSentAt_of_at? w.hmsg]
    have hvis3_full : v3 =
        ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr3_pre).toList, .preKeyRecv, none⟩ ::
        rngEntry (randTerm tr3_pre.length 32) ::
        ⟨.accept, [w.m], .single,
          DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone
            tr3_pre (bobStartTr tr3_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
              w.pqSalt w.m)⟩ ::
        exposures tr3_pre (bobStartTr tr3_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
          w.pqSalt w.m) := by
      rw [hvis3_eq, hview, w.next_eq 0]
      unfold bobVis
      rw [hrec_terms, newRandoms_bobStartTr, receivedPlaintext_bobStartTr]
      rfl
    obtain ⟨hinp3_eq, _, hdrs3_eq⟩ :=
      split_vis_recv_rng (hv3_split.symm.trans hvis3_full) hw_accept3
    have hrng_mem3 : rngEntry (randTerm tr3_pre.length 32) ∈ vis₁ := by
      apply hsub_v3; rw [hv3_split, hdrs3_eq]; simp
    rw [hdrs3_eq] at hdr3
    have hdhs_gam : gamma interp S g (randTerm tr3_pre.length 32) = dagBytes 127 :=
      (drawsMatch_single_pin hgwf hrng_mem3 hdr3).trans ev3_coins_take32
    have hw_ikB : w.ikB = ikB := by
      rcases pki_pin_st hpki3_pre w.hik with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
      · exact absurd hp (by decide)
      · injection hk
      · injection hk with hkind _; cases hkind
      · injection hk with hkind _; cases hkind
    have hw_spk : w.spk = spkB := by
      rcases pki_pin_st hpki3_pre w.hspk with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
      · exact absurd hp (by decide)
      · injection hk with hkind _; cases hkind
      · injection hk
      · injection hk with hkind _; cases hkind
    have hw_pq : w.pqsk = pqskB := by
      rcases pki_pin_st hpki3_pre w.hpq with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
      · exact absurd hp (by decide)
      · injection hk with hkind _; cases hkind
      · injection hk with hkind _; cases hkind
      · injection hk
    have hw_opk : w.opk = none := (stOpt_opk_none_of_pkiUnchanged hpki3_pre w.hopk).2
    have hw_ikA : w.ikAPk = dhPk ikA := by
      rcases pki_pin_reg hpki3_pre w.hreg with ⟨_, hk, _⟩ | ⟨hp, _, _⟩
      · exact hk
      · exact absurd hp (by decide)
    obtain ⟨hcnt_pc2, hek_pc2, hrk_pc2, hct_pc2⟩ := p_c2_wire_pins
    rw [hinp3_eq] at hrf3
    dsimp only [ReadsFaithfully, List.cons_append] at hrf3
    rcases hrf3 with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂', hp₂', hFaith⟩
    cases parsePreKeyWire_ev3.symm.trans hp₁
    cases parsePreKeyWire_ev3.symm.trans hp₂'
    have hek_gam : gamma interp S g w.ek = lit_ekPk := by
      have hdrop := congrArg (List.drop 1) hbk₁
      rw [List.drop_take] at hdrop
      exact hdrop.symm.trans hek_pc2
    have hct_gam : gamma interp S g w.ct = compKyberCt1 := by
      rw [hct_pc2] at hct₁
      unfold kyberKey at hct₁
      exact (List.cons.inj (Option.some.inj hct₁)).2.symm
    rcases hFaith with ⟨msg_f, hparse_f, _, _, _, _, hrk_w_p, _, hctr_w_p, _⟩
    rw [w.hparse] at hparse_f
    injection hparse_f with hmsg_eq; subst hmsg_eq
    have hcnt1_nat : w.msg.counter.toNat = 1 := hctr_w_p.trans hcnt_pc2
    have hcnt1 : w.msg.counter = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt1_nat)
    have hrk_msg_gam : gamma interp S g w.msg.ratchetKey = lit_dhsAPk :=
      hrk_w_p.trans hrk_pc2
    have hw_out_opk : w.out.opk = none := by
      show w.opk.map dhPk = none; rw [hw_opk]; rfl
    have ⟨hnt_b, hBobDone⟩ := noThreat_and_bobDone_bobStartTr_cnt1
      (b := "bob") (a := "alice") (c' := w.c') (spqr' := w.spqr')
      (key := w.key) (seed := w.seed) (pqSalt := w.pqSalt) (m := w.m)
      hnt3_pre hw_out_opk hcnt1_nat
    have hreach_b : (bobStartTr tr3_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
        w.pqSalt w.m).Reachable reachability := htr3_next ▸ hreach4
    have hinv_b := spqrInv_of_reachable _ hreach_b
    have hw_ct_eq : w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm
        (randTerm (tr0_pre.length + 1) 32)).1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbd_or⟩ :=
        hinv_b.bobDone "bob" "alice" w.out.ikB w.out.ikA w.out.spk w.out.pqpk none
          w.out.ek w.out.ct w.out.keys (tr3_pre.length + 2) hBobDone
      rcases hbd_or with ⟨j, a', b', spk', opk', _, hAliceAt⟩ | ⟨k, hkc, _⟩ | ⟨k, hks, _⟩ | ⟨k, hkb, _⟩
      · have hj_some : some (tr0_pre.length + 5) = some j := by
          apply hnt_b.2.2.2 j a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct w.out.keys
          rw [DY.Trace.getEventAt_eq_1]
          rw [DY.Trace.EventLoggedAt_eq_1] at hAliceAt
          rw [hAliceAt]
        injection hj_some with hj_eq; subst hj_eq
        obtain ⟨t0, _, ht0_eq, _, _, _, _, hAliceAgr, _⟩ :=
          hinv_b.aliceDone a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct
            w.out.keys (tr0_pre.length + 5) hAliceAt
        have ht0 : t0 = tr0_pre.length := by omega
        subst ht0
        have hct_fst := congrArg Prod.fst hAliceAgr
        dsimp only [DY.Libsignal.PQXDH.aliceAgreement] at hct_fst
        have hout_ct : w.out.ct = w.ct := rfl
        have hout_pq : w.out.pqpk = DY.PQKem.kemPk pqskB := by
          show DY.PQKem.kemPk w.pqsk = _; rw [hw_pq]
        have hpq_term : r.pqpkPubTerm = DY.PQKem.kemPk pqskB := by
          dsimp only [ProtocolSetup.pqpkPubTerm]
          rw [setupPublic_6_bridge r hNe]
          rfl
        rw [hout_ct, hout_pq, ← hpq_term] at hct_fst
        exact hct_fst
      · exfalso
        apply hnt_b.1 k "alice" w.out.ikA
        rw [DY.Trace.getEventAt_eq_1]
        rw [DY.Trace.EventLoggedAt_eq_1] at hkc; rw [hkc]
      · exfalso
        apply hnt_b.2.1 k "bob" w.out.spk
        rw [DY.Trace.getEventAt_eq_1]
        rw [DY.Trace.EventLoggedAt_eq_1] at hks; rw [hks]
      · exfalso
        apply hnt_b.2.2.1 k
        rw [DY.Trace.getEventAt_eq_1]
        rw [DY.Trace.EventLoggedAt_eq_1] at hkb; rw [hkb]
    have hsetup_pk_eq_skr : setup.kyberPk = skrSetup.kyberPk := rfl
    have hsetup_sk_eq_skr : setup.kyberSec = skrSetup.kyberSec := rfl
    have hnot_km : ¬ KyberMismatchOn interp r S g p_c2 ⟨w.ek, w.ct, w.raw⟩ :=
      not_kyberMismatchOn_of_kemEncap_bounded hReal hw_ct_eq
        (by rw [hpk_bytes]; exact hk_lens.2.2.2.1)
        (by rw [hsk_bytes]; exact hk_lens.2.2.2.2.1)
        (by rw [he1_gam]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hpk_bytes, hsetup_pk_eq_skr, he1_gam]; exact cert_kyber_enc)
        (by rw [hsk_bytes, hsetup_sk_eq_skr]; exact cert_kyber_dec)
    have hsec_eq := setupSecret_eq r hNe
    have hs0_eq : setupSecret r 0 = ikA := hsec_eq.1
    have hs1_eq : setupSecret r 1 = ikB := hsec_eq.2.1
    have hs2_eq : setupSecret r 2 = spkB := hsec_eq.2.2.1
    have hs4_eq : setupSecret r 4 = pqskB := hsec_eq.2.2.2.1
    have hgam_sec := gamma_setupSecret interp r S g hCompat hNe
    have hikA_sk_gam : gamma interp S g ikA = setup.aliceId := by
      rw [← hs0_eq, hgam_sec.1, haliceId_r]
    have hikA_gam : gamma interp S g (dhPk ikA) = lit_ikAPk := by
      have h_aid : setup.aliceId = skrSetup.aliceId := rfl
      rw [gamma_dhPk_real S g hReal (by rw [hikA_sk_gam]; exact hk_lens.1), hikA_sk_gam, h_aid]
      exact cert_ikAPk
    have hikB_gam : gamma interp S g ikB = setup.bobId := by
      rw [← hs1_eq, hgam_sec.2.1, hbobId_r]
    have hspk_gam : gamma interp S g spkB = setup.spk := by
      rw [← hs2_eq, hgam_sec.2.2.1, hspk_r]
    obtain ⟨ss_w, hdec_w, hss_w_gam⟩ :=
      gamma_kemSS_of_not_implicitReject interp r S g p_c2 ⟨w.ek, w.ct, w.raw⟩ compKyberCt1
        hCompat hNe hnot_km hct_pc2 compKyberCt1_length hct_gam
    rw [kyberDecaps_compKyberCt1_real hReal hsk_comp, ← dagBytes71_eq_compKyberSs1] at hss_w_gam
    rw [hs4_eq] at hdec_w
    have hagree_w := w.hagree
    rw [hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA] at hagree_w
    have hkeys_w : w.keys = pqxdhKdf (pqxdhIkm (agree (dhPk ikA) spkB)
        (agree w.ek ikB) (agree w.ek spkB) none ss_w) := by
      unfold DY.Libsignal.PQXDH.bobAgreement at hagree_w
      dsimp only [Pure.pure] at hagree_w
      rw [hdec_w] at hagree_w
      injection hagree_w with hk_eq
      exact hk_eq.symm
    have hrk0_gam : gamma interp S g w.keys.rk = lit_keysRk := by
      rw [hkeys_w, (gamma_pqxdhKdf interp S g _).1, gamma_pqxdhIkm]
      simp only [Option.map_none, gamma_agree interp hEq, hikA_gam, hikB_gam, hspk_gam,
        hek_gam, hss_w_gam]
      rw [interp_x25519Dh_real hReal hk_lens.2.2.1 (by rw [← cert_ikAPk]; exact x25519PubBytesFast_length _),
          interp_x25519Dh_real hReal hk_lens.2.1 hk_lens.2.2.2.2.2.2.1,
          interp_x25519Dh_real hReal hk_lens.2.2.1 hk_lens.2.2.2.2.2.2.1]
      have hdh1_b : x25519DhBytesFast setup.spk lit_ikAPk =
          x25519DhBytesFast skrSetup.aliceId lit_spkBPk := by decide +kernel
      have hdh2_b : x25519DhBytesFast setup.bobId lit_ekPk =
          x25519DhBytesFast (dagBytes 67) lit_ikBPk := by decide +kernel
      have hdh3_b : x25519DhBytesFast setup.spk lit_ekPk =
          x25519DhBytesFast (dagBytes 67) lit_spkBPk := by decide +kernel
      rw [hdh1_b, cert_dh1, hdh2_b, cert_dh2, hdh3_b, cert_dh3]
      unfold pqxdhIkmBytes Symbolic.Swarm.CREF.TR.discontinuityBytes
      dsimp only
      rw [hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal, tr_pqxdhLabelBytes_eq,
          cert_pqPrk]
      dsimp only [hkdfBlock1Fast]
      exact cert_keysRk
    have hc'_eq : w.c' =
        { bobRatchetedChain w.keys w.msg.ratchetKey w.spk with
            chainKey := (kdfCk (chainKeyAt
              (bobRatchetedChain w.keys w.msg.ratchetKey w.spk).chainKey 1)).1
            index := 2 } := by
      have hcons := w.hcons
      rw [hcnt1] at hcons
      change some _ = some (w.seed, w.c') at hcons
      exact (Prod.mk.inj (Option.some.inj hcons)).2.symm
    have hc'Rk : w.c'.ratchetKey = w.msg.ratchetKey := by rw [hc'_eq]; rfl
    have hc'Ck_gam : gamma interp S g w.c'.chainKey = lit_stA2Cks := by
      have hck : w.c'.chainKey =
          (kdfCk (kdfCk (createChain w.keys.rk w.msg.ratchetKey spkB).2).1).1 := by
        rw [hc'_eq]; dsimp only [bobRatchetedChain, chainKeyAt]; rw [hw_spk]
      rw [hck, gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
          gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
          gamma_createChain_snd_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam]
      have hdhInit_b : x25519DhBytesFast setup.spk lit_dhsAPk =
          x25519DhBytesFast (dagBytes 72) lit_spkBPk := by decide +kernel
      rw [hdhInit_b, cert_dhInit, cert_stA0Prk]
      unfold hkdfBlock2Fast
      rw [forceListBV8_eq]; dsimp only [hkdfBlock1Fast]
      rw [cert_stA0Rk, cert_stA0Cks, cert_stA1Cks, cert_stA2Cks]
    let stB3 := rpkR_finalSt w
    have hstB3_rk : gamma interp S g stB3.rk = lit_rkB3 := by
      show gamma interp S g
        (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).1 = lit_rkB3
      have hout_rk : w.out.keys = w.keys := rfl
      have hout_spk : w.out.spkSk = w.spk := rfl
      have hdhInit_b : x25519DhBytesFast setup.spk lit_dhsAPk =
          x25519DhBytesFast (dagBytes 72) lit_spkBPk := by decide +kernel
      rw [hout_rk, hout_spk, hw_spk,
          gamma_createChain_fst_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr3_pre.length 32)
            (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
          gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, hdhInit_b, cert_dhInit, cert_stA0Prk]
      dsimp only [hkdfBlock1Fast]
      rw [cert_stA0Rk, cert_dhBob, cert_stBPrk, cert_rkB3]
    have hstB3_dhs : gamma interp S g stB3.dhs = dagBytes 127 := hdhs_gam
    have hstB3_cks : gamma interp S g stB3.cks = lit_cksB3 := by
      show gamma interp S g
        (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).2 = lit_cksB3
      have hout_rk : w.out.keys = w.keys := rfl
      have hout_spk : w.out.spkSk = w.spk := rfl
      have hdhInit_b : x25519DhBytesFast setup.spk lit_dhsAPk =
          x25519DhBytesFast (dagBytes 72) lit_spkBPk := by decide +kernel
      rw [hout_rk, hout_spk, hw_spk,
          gamma_createChain_snd_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr3_pre.length 32)
            (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
          gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, hdhInit_b, cert_dhInit, cert_stA0Prk]
      unfold hkdfBlock2Fast
      rw [forceListBV8_eq]; dsimp only [hkdfBlock1Fast]
      rw [cert_stA0Rk, cert_dhBob, cert_stBPrk, cert_rkB3, cert_cksB3]
    have hstB3_recv : stB3.recv = [w.c'] := by
      show setRecvChain [bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk] w.c' = [w.c']
      unfold setRecvChain bobRatchetedChain
      dsimp only [List.map]
      rw [hc'Rk, beq_self_eq_true]
      rfl
    have huniq_bob3 : ∀ idx st,
        (((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr3_pre).at? idx :
          Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3 := by
      intro idx st hat
      rw [htr3_next] at hat
      rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨_, _, hst_eq⟩
      · exact False.elim (hnoBob3_pre idx st h0)
      · exact hst_eq
    -- Advance across `pre4` and analyze Call 4 (`s4 = messageDecryptSkipped`)
    set tr4_pre := runSteps pre4 ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr3_pre)
    have ⟨_, hwf4_rest⟩ := reachable_runSteps_of_stepsWF pre4 hreach4 (hss4 ▸ hwf4)
    have hPost4 : BobPostReal interp S g tr3_pre.length skIdx0 false tr4_pre :=
      bobPostReal_runSteps_invisible hInv4
        (stepsWF_append_left pre4 (s4 :: ss5) _ (hss4 ▸ hwf4))
        hPost3
    have huniq_bob4_pre : ∀ idx st,
        (tr4_pre.at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3 :=
      bobState_runSteps_network pre4 _ hnet4 huniq_bob3
    have hrm4_orig := hrm4
    have ⟨_, hParty4, hCmd4, hPeer4, hokStep4, _, _, _, _, _, _, _, _, _, _, hPath4⟩ := hrm4
    rcases step_of_recv_bob halice hParty4 hCmd4 hPeer4 with
      ⟨kh4, regA4, mh4, pqIdx4, spqrIdx4, rfl⟩ |
      ⟨stIdx4, msgIdx4, pqIdx4, spqrIdx4, rfl⟩ |
      ⟨stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4, rfl⟩
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, ek, _, _, _, hi, hek⟩ := hPost4.hasBobDone
      exact hPath4 p_c1 parsePreKeyWire_ev4 ⟨ek, mem_bobDoneBaseKeys_of_loggedAt hi, hek⟩
    · exfalso
      have hok4 : ((messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome = true := by
        rwa [show (Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).ok tr4_pre =
          ((messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome from
          stepIn_ok messageDecrypt.reachability ("bob", stIdx4, msgIdx4, pqIdx4, spqrIdx4) tr4_pre] at hokStep4
      have hView4 : stepView (.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4) tr4_pre true =
          DY.Libsignal.Composed.Refinement.decVis tr4_pre
            ((Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).next tr4_pre) stIdx4 msgIdx4 true ++
            exposures tr4_pre ((Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).next tr4_pre) := by
        unfold stepView; simp only [hokStep4, ↓reduceIte]
      unfold messageDecrypt at hok4
      obtain ⟨st, hst, h1, _⟩ := run_bind_isSome hok4
      rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at h1
      have hShape4 := hPost4.bobStates stIdx4 st (getLocalState_tr_some hst)
      obtain ⟨msg, hmsg, h2, _⟩ := run_bind_isSome h1
      obtain ⟨raw, hat, hp, hmsgTr⟩ := receiveSignalMsg_some hmsg
      rw [hmsgTr] at h2
      obtain ⟨pend, hdec, _, _⟩ := run_bind_isSome h2
      have hcnt4 := msg_c1_counter_of_decVis_runMatches hrm4_orig rfl runWrapped_ev4 hView4 hat hp
      have hmacLt4 := (_root_.Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg
        (hPost4.netStamps raw (Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.baseAttackerKnows hat)) hp).2.1
      exact not_decryptInMemory_c1_real hShape4 hcnt4 hmacLt4 (Option.isSome_iff_exists.mpr ⟨pend, hdec⟩)
    · have hok4 : ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome = true := by
        rwa [show (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).ok tr4_pre =
          ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome from
          stepIn_ok messageDecryptSkipped.reachability
            ("bob", stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4) tr4_pre] at hokStep4
      have hnext4 : (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).next tr4_pre =
          ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).2.val :=
        stepIn_next messageDecryptSkipped.reachability
          ("bob", stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4) tr4_pre
      unfold messageDecryptSkipped at hok4 hnext4
      obtain ⟨st, hst, h1, htr1⟩ := run_bind_isSome hok4
      rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at h1 htr1
      have hst_eq_stB3 : st = stB3 := huniq_bob4_pre stIdx4 st (bks_stored_of_getLocalState hst)
      subst hst_eq_stB3
      obtain ⟨msg, hmsg, h2, htr2⟩ := run_bind_isSome h1
      obtain ⟨_, _, _, hmsgTr⟩ := receiveSignalMsg_some hmsg
      rw [hmsgTr] at h2 htr2
      obtain ⟨e, he, h3, htr3⟩ := run_bind_isSome h2
      obtain ⟨heLog, heTr⟩ := getEntry_trEv_some he
      rw [heTr] at h3 htr3
      rcases hev : e.ev with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sInfo, pk, n, seed, rIdx, src⟩ | _
      all_goals try (rw [hev, DY.Traceful.run_failure] at h3; cases h3)
      rw [hev] at heLog h3 htr3
      dsimp only at h3 htr3
      have hskEq : skIdx4 = skIdx0 := hPost4.onlySk0 skIdx4 sInfo pk n seed rIdx src heLog
      subst skIdx4
      obtain ⟨_, hg1, h4, htr4⟩ := run_bind_isSome h3
      rw [(guard_some (Option.isSome_iff_exists.mpr ⟨_, hg1⟩)).2] at h4 htr4
      obtain ⟨_, hg2, h5, htr5⟩ := run_bind_isSome h4
      obtain ⟨_, hg2Tr⟩ := guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hg2⟩)
      rw [hg2Tr] at h5 htr5
      rcases hspqr : DY.Spqr.spqrRecv stB3.spqr msg.pqRatchet spqrIdx4 with _ | ⟨spqr', key⟩
      · simp [hspqr, DY.Traceful.run_failure] at h5
      rw [hspqr] at h5; dsimp only at h5
      obtain ⟨_, _, h6, htr6⟩ := run_bind_isSome h5
      rw [(sendMessage_run key tr4_pre).2] at h6 htr6
      set trN : ExecTrace := tr4_pre.append (NetE key)
      obtain ⟨pqSalt, _, h7, htr7⟩ := run_bind_isSome h6
      rw [Symbolic.Swarm.COMPOSED.CompTrace.receiveMessage_snd] at h7 htr7
      obtain ⟨m, _, _, htr8⟩ := run_bind_isSome h7
      rw [Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace] at htr8
      set trU : ExecTrace := trN.append (TREvE (.SkippedKeyUsed sInfo skIdx0))
      set trR : ExecTrace := trU.append (TREvE (.Received "bob" stB3.peer pk n m))
      set trM : ExecTrace := trR.append (TREvE (.MessageKey sInfo .receiver seed pqSalt n rIdx stIdx4))
      have hMLogged : trM.EventLoggedAt (TREvent.MessageKey sInfo .receiver seed pqSalt n rIdx stIdx4) trR.length :=
        eventLoggedAt_here trR _
      conv_rhs at htr8 =>
        dsimp only [DY.Libsignal.TripleRatchet.logMessageKeyAndStore]
        rw [run_bind_snd, (logEvent_tr_run _ trN).1, (logEvent_tr_run _ trN).2]
        dsimp only
        rw [run_bind_snd, (logEvent_tr_run _ trU).1, (logEvent_tr_run _ trU).2]
        dsimp only
        rw [run_bind_snd, (logEvent_tr_run _ trR).1, (logEvent_tr_run _ trR).2]
        dsimp only
        rw [(storeLocalState_tr_run "bob" _ trM).2]
      set stB4 : TRState := { stB3 with spqr := spqr' }
      have hEnd4 : (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre =
          trM.append (TRStE "bob" stB4) := by
        rw [hnext4, htr1, htr2, htr3, htr4, htr5, hspqr]; dsimp only; rw [htr6, htr7, htr8]
      have hrt : runTrace r ss₁ =
          runSteps ss5 ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) := by
        unfold runTrace
        rw [hss0, hss1, hss2, hss3, hss4]
        simp only [runSteps_append, runSteps, tr0_pre, tr1_pre, tr2_pre, tr3_pre, tr4_pre]
      have hOnlyPq4 : OnlyBobPq r ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) := by
        have hpq0 := onlyBobPq_step_invisible_or_party (.inr hrm0.1)
          (onlyBobPq_runSteps_invisible pre0 hInv0 (onlyBobPq_setupTrace halice hbob hopk))
        have hpq1 := onlyBobPq_step_invisible_or_party (.inr hrm1.1)
          (onlyBobPq_runSteps_invisible pre1 hInv1 hpq0)
        have hpq2 := onlyBobPq_step_invisible_or_party (.inr hrm2.1)
          (onlyBobPq_runSteps_invisible pre2 hInv2 hpq1)
        have hpq3 := onlyBobPq_step_invisible_or_party
          (s := .bobStart "bob" "alice" kh regA mh pqIdx spqr) (.inr rfl)
          (onlyBobPq_runSteps_invisible pre3 hInv3 hpq2)
        exact onlyBobPq_step_invisible_or_party
          (s := .messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4) (.inr rfl)
          (onlyBobPq_runSteps_invisible pre4 hInv4 hpq3)
      have hInvAfter4 : BobLeakInv r skIdx0 stB4
          ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) := by
        refine ⟨hOnlyPq4, ?_, ?_, ?_⟩
        · intro idx s' pk' n' seed' rIdx' src' hev'
          have he' := eventLoggedAt_of_getEventAt_tr hev'
          rw [hEnd4] at he'
          have he1 := Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he'
          rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he1 with ⟨_, he2⟩ | ⟨_, hEq⟩
          · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he2 with ⟨_, he3⟩ | ⟨_, hEq⟩
            · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he3 with ⟨_, he4⟩ | ⟨_, hEq⟩
              · exact hPost4.onlySk0 idx s' pk' n' seed' rIdx' src'
                  (Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he4)
              · cases hEq
            · cases hEq
          · cases hEq
        · intro s' pk' n' seed' rIdx' src' hev'
          have he' := eventLoggedAt_of_getEventAt_tr hev'
          rw [hEnd4] at he'
          have he1 := Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he'
          rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he1 with ⟨_, he2⟩ | ⟨_, hEq⟩
          · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he2 with ⟨_, he3⟩ | ⟨_, hEq⟩
            · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he3 with ⟨_, he4⟩ | ⟨_, hEq⟩
              · have he0 : tr4_pre.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') skIdx0 :=
                  Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he4
                rw [DY.Trace.EventLoggedAt_eq_1] at he0 heLog
                have hSame := he0.symm.trans heLog
                injection hSame with hEntry; injection hEntry with hEv
                cases hEv
                rw [hEnd4]
                exact ⟨pqSalt, stIdx4, trR.length,
                  eventLoggedAt_mono (DY.Trace.append_le trM _) hMLogged⟩
              · cases hEq
            · cases hEq
          · cases hEq
        · intro idx st hget hcur
          rw [hEnd4] at hget hcur
          refine bob_pin_current_snapshot_here
            (Symbolic.Swarm.CREF.at?_append_length trM _)
            (fun j s hj hat => ?_)
            (fun i s hat => ?_)
            hget hcur
          · have hlen : (trM.append (TRStE "bob" stB4)).length = trM.length + 1 := by
              simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
            rw [Symbolic.Swarm.CREF.at?_ge_length _ (by omega)] at hat
            cases hat
          · rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hp⟩
            · rcases at?_append_cases hat0 with ⟨_, hat1⟩ | ⟨_, hp⟩
              · rcases at?_append_cases hat1 with ⟨_, hat2⟩ | ⟨_, hp⟩
                · rcases at?_append_cases hat2 with ⟨_, hat3⟩ | ⟨_, hp⟩
                  · rcases at?_append_cases hat3 with ⟨_, hat4⟩ | ⟨_, hp⟩
                    · rw [huniq_bob4_pre i s hat4]; rfl
                    · cases hp
                  · cases hp
                · cases hp
              · cases hp
            · simp only [TRStE, proj_inj_eq, Option.some.injEq] at hp
              injection hp with h1; injection h1 with _ hs_eq; subst hs_eq; rfl
      refine ⟨skIdx0, stB4, w.c', ?_, hstB3_rk, hstB3_dhs, hstB3_cks, hstB3_recv, hc'Ck_gam⟩
      rw [hrt]
      exact bobLeakInv_runSteps_invisible ss5 hInv5 hInvAfter4

/-- `N20SkippedMessageKeyFindWithoutRemoveCli.trace` admits no valid symbolic explanation under
`CliSetupMatchesRealPinned setup iw r`. -/
theorem not_explains_trace_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (hf : CliSetupMatchesRealPinned setup iw r) :
    ∀ S g ss vis, ¬ Explains iw.1 r S g ss vis trace := by
  intro S g ss vis hex
  have ⟨⟨⟨_, _, _, _, _, _, _, hsec1, hsec2, _, _, _, hkyb, _, _, _⟩, _, _⟩, _, halice, hbob⟩ := hf
  have hgs : GhostAndSemMatchSetup iw.1 r S g := hex.1
  rw [trace_eq] at hex
  have hex_split : Explains iw.1 r S g ss vis
      ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] ++
       [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]) := hex
  obtain ⟨ss₁, ss₂, vis₁, vis₂, _, _, _, hex₁, hwf₂, hm₂⟩ := explains_append_split hex_split
  obtain ⟨skIdx0, stB4, c1, hInv4, hrk, hdhs, hcks, hrecv, hck1⟩ :=
    prefix_bob_leak_inv hf hex₁
  have hne := lit_seed1_ne_bob_keys
  have hk_lens := n20_key_lengths
  obtain ⟨hspqr_seed, tr', ss', vs', hInv5, hwf', hm'⟩ :=
    bob_leak_forces_spqr hInv4 hwf₂ hm₂ hgs halice hbob
      (by rw [leakSeed0_eq_lit, hsec1]; exact hne.1)
      (by rw [leakSeed0_eq_lit, hsec2]; exact hne.2.1)
      (by rw [leakSeed0_eq_lit, hkyb]; exact hne.2.2.1)
      ⟨by rw [leakSeed0_eq_lit, hrk]; exact hne.2.2.2.1,
       by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
      ⟨by rw [leakSeed0_eq_lit, hdhs]; exact hne.2.2.2.2.1,
       by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
      ⟨by rw [leakSeed0_eq_lit, hcks]; exact hne.2.2.2.2.2.1,
       by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
      (fun c hc => by
        rw [hrecv] at hc; rcases List.mem_singleton.mp hc with rfl
        exact ⟨by rw [leakSeed0_eq_lit, hck1]; exact hne.2.2.2.2.2.2,
               by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩)
  have hspqr_len32 : (gamma iw.1 S g stB4.spqr).length = 32 := by
    rcases hspqr_seed with h | h
    · have hl := congrArg List.length h
      rw [leakSeed0_eq_lit, hk_lens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hl
      exact hl.symm
    · have hl := congrArg List.length h
      rw [leakSeed0_eq_lit, hk_lens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, clamp_length] at hl
      exact hl.symm
  have hspqr_ne32 : leakSpqr.length ≠ 32 := by rw [leakSpqr_length]; decide
  have hspqr_ne3169 : leakSpqr.length ≠ 3169 := by rw [leakSpqr_length]; decide
  obtain ⟨hspqr_spqr, _⟩ :=
    bob_leak_forces_spqr hInv5 hwf' hm' hgs halice hbob
      (ne_and_ne_clamp_of_len' hspqr_ne32 (by rw [hsec1]; exact hk_lens.2.1)).1
      (ne_and_ne_clamp_of_len' hspqr_ne32 (by rw [hsec2]; exact hk_lens.2.2.1)).1
      (fun h => hspqr_ne3169 ((congrArg List.length h).trans (by rw [hkyb]; exact hk_lens.2.2.2.2.2.1)))
      (ne_and_ne_clamp_of_len' hspqr_ne32 (by rw [hrk]; exact hk_lens.2.2.2.2.2.2.2.2.2.1))
      (ne_and_ne_clamp_of_len' hspqr_ne32 (by rw [hdhs]; exact hk_lens.2.2.2.2.2.2.2.2.1))
      (ne_and_ne_clamp_of_len' hspqr_ne32 (by rw [hcks]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.1))
      (fun c hc => by
        rw [hrecv] at hc; rcases List.mem_singleton.mp hc with rfl
        exact ne_and_ne_clamp_of_len' hspqr_ne32
          (by rw [hck1]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.2.1))
  rcases hspqr_spqr with h | h
  · exact hspqr_ne32 ((congrArg List.length h).trans hspqr_len32)
  · exact hspqr_ne32 ((congrArg List.length h).trans ((clamp_length _).trans hspqr_len32))

end Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
