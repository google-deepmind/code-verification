/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Blocks 2 & 3: Trivial Non-Collisions, `.send` Memo Projection, and Black-Box `NoValidRecv` Lift

Proves:
1. Unconditional `NextEventCollidesKeygen` refutations on `.init`, `.keygen`, non-exit-0 `.recv`,
   and non-v4 `.recv` (`not_nextEventCollidesKeygen_init`, `not_nextEventCollidesKeygen_keygen`,
   `not_nextEventCollidesKeygen_recv_rejected`, `not_nextEventCollidesKeygen_recv_nonV4`);
2. Unconditional `.send` memo-collision projection `memoCollisionOnKeygen_send_to_legacy` and
   `not_nextEventCollidesKeygen_send_of_legacy_noMemo` (for any `withOpk ∈ {false, true}`, any
   prefix, and any `.send` plaintext with `ev.input.length ≠ 32 ∧ ev.input.length ≠ 64`);
3. Black-box `NextEventCollidesKeygen → NextEventCollides` on `.send` after prefixes with no
   exit-0 `.recv` and no OPK-`init`, yielding turnkey `specHalfKeygen_of_legacy_noValidRecv`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHState PQXDHEvent PreKeyMsgHandles
   agree aliceAgreement aliceHandshake bobAgreement bobHandshake discontinuity encodeEC encodeKEM
   errToOption getKey lookupIdentity pqxdhIkm pqxdhKdf pqxdhLabel)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg TRState chainKeyAt
   computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep ensureReceiverChain
   exposeKey exposeSkipped exposeSpqr findRecvChain guardTrace hkdfBlock1 hkdfBlock2 hkdfBlock3
   hmac initAliceState initBobState kdfCk kdfRk lit litByte logMessageKeyAndStore logSkippedKeys
   messageDecrypt messageDecryptSkipped messageEncrypt parseTrSignalMsg pushRecvChain
   receiveSignalMsg recvHalfStep setRecvChain spqrB2A trHonestWireMsg trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry ConcretizedTerm Explains Ghost GhostWF MatchesEvents
   MatchesEventsAt MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup RunMatches Step StepsWF
   VisByteLayout VisEntry VisEventKind aliceDraws aliceVis assumedInjective concretizeAll
   concretizeConcat concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemPk
   concretizeKemRej concretizeKemSS concretizeLit concretizeRandom concretizeSign
   concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey concretizeSpqrRecvState
   concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym
   concretizeTrWire concretizeTrunc concretizeVariant concretizeVk decVis encDraws encSendEntry
   encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx exposures gamma gamma' invertEntry kyberCoinEntries
   lastSent litOf newIndices newRandoms node opaqueNode pendingPreKey plaintextTerms prefixTerms
   principalTerms ptEntryAt randTerm rngEntry runSteps runTrace setupTrace spqrKeyNode stepIn
   stepView storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot NextEventCollides PrefixExplainingGhosts RealSpqrMatch aliceUuid bobUuid
   realCliHooks serializeAddresses)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg CollisionAfterExplainedPrefixKeygen
   ExplainsKeygen ExternContractsHoldKeygen GhostWFKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
   MatchesEventsKeygen MemoCollisionOnKeygen NextEventCollidesKeygen PrefixExplainingGhostsKg
   RealPrimsMatchKg assumedInjectiveKg keygenCoinsLen keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce
   keygenSpkSec plaintextTermsKg prefixTermsKeygen principalTermsKeygen ptEntryAtKg realOpaqueSem
   runTraceN setupRandomsAtN setupTraceN storedSecretsKg storedStatesN)
open Symbolic.BugInjection
  (KeygenFitsPinned KeygenWitnessRec PQXDHSpqrSetup cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_cases at?_append_eq at?_append_of_lt baseAttackerKnows_append_cEv
   baseAttackerKnows_append_ev baseAttackerKnows_append_net baseAttackerKnows_append_rnd
   baseAttackerKnows_append_st baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE at?_append_eq_of_proj setupTr4 setupTr5)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_append_eq concatPrefixes_cons concatPrefixes_nil
   recvChain_serialize_eq recvList_serialize_cons recvList_serialize_nil
   serialize_local_pqxdh_eq_bridge serialize_local_tr_eq_bridge slowBytes_serialize_eq
   slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq
   uint32_serialize_singleton)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (runSteps_append runSteps_le step_le_next)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk baseLen checkEnvEventClean checkEventsCompat
   checkEventsCompatAt checkEventsCompatAt_split checkRunEventCompat
   cliSetupMatchesRealPinned_of_keygen cmdEq_eq_true_iff envEventEq_eq_true_iff
   extractBobPub_of_partyPublicMatches patchInterpForKeygen_externContracts
   realSpqrMatch_bridgeSem setupLeakForbiddenBytes setupRandomsAtN_eq setupTraceNExplicit
   setupTraceN_eq_explicit setupTraceN_length_eq setupTrace_length_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind concat_inj rec_eq_concretizeAll tagTerm termDepth termDepth_concat
   termDepth_dhPk termDepth_dh_pack termDepth_kdf termDepth_kemEncap termDepth_kemPk
   termDepth_kemRej termDepth_kemSS termDepth_lit termDepth_rand termDepth_sign
   termDepth_spqrChainKey termDepth_spqrInit termDepth_spqrRecvKey termDepth_spqrRecvSt
   termDepth_spqrSendKey termDepth_spqrSendMsg termDepth_spqrSendSt termDepth_sym
   termDepth_trWire termDepth_trunc termDepth_var termDepth_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign projGhost projTerm projTerm_concat
   projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap projTerm_kemPk projTerm_kemRej
   projTerm_kemSS projTerm_lit projTerm_rand projTerm_sign projTerm_spqrChainKey projTerm_spqrInit
   projTerm_spqrRecvKey projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg
   projTerm_spqrSendSt projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
   safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf safeTerm_kemEncap safeTerm_kemPk
   safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand safeTerm_sign safeTerm_spqrChainKey
   safeTerm_spqrInit safeTerm_spqrRecvKey safeTerm_spqrRecvSt safeTerm_spqrSendKey
   safeTerm_spqrSendMsg safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire safeTerm_trunc
   safeTerm_var safeTerm_vk unprojTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed ProjHyps fillAllowed_concat fillAllowed_dhPk fillAllowed_dh_pack fillAllowed_kdf
   fillAllowed_kemEncap fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS fillAllowed_lit
   fillAllowed_rand fillAllowed_sign fillAllowed_spqrChainKey fillAllowed_spqrInit
   fillAllowed_spqrRecvKey fillAllowed_spqrRecvSt fillAllowed_spqrSendKey fillAllowed_spqrSendMsg
   fillAllowed_spqrSendSt fillAllowed_sym fillAllowed_trWire fillAllowed_trunc fillAllowed_var
   fillAllowed_vk gamma_projTerm projGhost_addr_projTerm projTerm_inj projTerm_randTerm
   safeTerm_randTerm unprojTerm_projTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (ExtraSetupKnown composed_attackerKnows_ind fillAllowed_computeMac fillAllowed_dh fillAllowed_kdfCk
   fillAllowed_litByte fillAllowed_literalToBytes fillAllowed_mono fillAllowed_spqrSend
   fillAllowed_trMsgKeys kemDecap_eq_some_iff projTRSignalMsg projTRState projTerm_dh
   safeTerm_computeMac safeTerm_kdfCk safeTerm_litByte safeTerm_literalToBytes safeTerm_spqrSend
   safeTerm_trMsgKeys safeTerm_verify_bob_eq_true)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (TRStateSafe TermSafe TraceDepthLe TraceRel baseTotal maxDepthTRState padNetSteps
   padNetSteps_invisible parseTrSignalMsg_subterms projStep projStep_cls projVisEntry projVisLayout
   safeTerm_ne_baseA safeTerm_randTerm_ge step_network_next step_network_preCond termSafe_mono
   termSafe_of_projKnowsInv trState_field_depths traceDepthLe_of_le traceRel_attackerKnows_bwd
   traceRel_attackerKnows_fwd traceRel_getMessageSentAt_inv traceRel_setup visEntry_term_depth)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
  (messageEncryptAbort_ok_false sim_aliceStart sim_bobStart sim_exposeKey sim_exposeSkipped
   sim_exposeSpqr sim_messageDecrypt sim_messageDecryptSkipped sim_messageEncrypt sim_network)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (ProjectedExplains ProjectedExplainsAt envMatches_proj env_leak_is_expose explainsKeygen_to_legacy
   expose_ok_of_stepView_cons not_explainsKeygen_of_legacy runMatches_proj stepView_terms_safe)

/-! ## 1. Unconditional `NextEventCollidesKeygen` Refutations (`.init`, `.keygen`, Rejected / Non-v4 `.recv`) -/

theorem not_nextEventCollidesKeygen_init {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {dir : String}
    (hcmd : ev.cmd = .init peer dir) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd]
  exact id

theorem not_nextEventCollidesKeygen_keygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {me : CryptoVerification.SignalSession.Address} {n : Nat}
    (hcmd : ev.cmd = .keygen me n) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd]
  exact id

theorem not_nextEventCollidesKeygen_recv_rejected {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : ev.cmd = .recv peer)
    (hrej : ∀ out, ev.exit ≠ some (0, out)) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd]
  rintro ⟨⟨out, hout⟩, _⟩
  exact hrej out hout

theorem not_nextEventCollidesKeygen_recv_nonV4 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : ev.cmd = .recv peer)
    (hnow : ev.input.head? ≠ some wireWhisperTag)
    (hnonV4 : ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd]
  rintro ⟨_, hbody⟩
  cases hinp : ev.input with
  | nil => rw [hinp] at hbody; exact hbody
  | cons tag body =>
    rw [hinp] at hbody hnow hnonV4
    rcases hbody with ⟨rfl, _⟩ | ⟨p, hp, hcase⟩
    · exact hnow rfl
    · have hne4 : p.version ≠ 4 := hnonV4 p hp
      rcases hcase with ⟨⟨_, hv4⟩, _⟩ | ⟨_, _, ⟨⟨x, hx⟩, _⟩⟩
      · exact hne4 hv4
      · obtain ⟨_, _, _, hpm, _⟩ := hx
        obtain ⟨p', hp', _, _, _, hv4', _⟩ := hpm
        rw [hp] at hp'
        injection hp' with heq
        subst heq
        exact hne4 hv4'

/-! ## 2. `gamma'` Memo Helpers, `assumedInjectiveKg`, and `Comparse` Serialization Decomposition -/

section GammaPrimeUnfold
unseal DY.Bytes

private theorem gamma'_randTerm_nz (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (hn : n ≠ 0) :
    gamma' i S g (randTerm ts n) =
      { bytes := g.σ ts n, shape := randTerm ts n,
        memo := [(randTerm ts n, randTerm ts n, g.σ ts n)] } := by
  unfold gamma'
  change ({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeRandom g)]
  simp only [concretizeRandom, hn, ↓reduceIte, node, List.flatMap_nil]
  rfl

private theorem gamma'_randTerm_zero (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) :
    gamma' i S g (randTerm ts 0) = { bytes := [], shape := litOf [], memo := [] } := by
  unfold gamma'
  change ({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeRandom g)]
  simp [concretizeRandom]

private theorem gamma'_lit_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (DY.Libsignal.Composed.Refinement.ofByteArray x.lit) x.pack x.pack [] := by
  unfold gamma'
  rw [rec_eq_concretizeAll concretizeLit]; rfl

private theorem gamma'_concat_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (l r : DY.Bytes) :
    gamma' i S g (DY.Concat.concat l r) =
      node ((gamma' i S g l).bytes ++ (gamma' i S g r).bytes) (DY.Concat.concat l r)
        (DY.Concat.concat (gamma' i S g l).shape (gamma' i S g r).shape)
        [gamma' i S g l, gamma' i S g r] := by
  unfold gamma'
  change ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll concretizeConcat]; rfl

private theorem gamma'_dhPk_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    gamma' i S g (DY.DiffieHellman.dhPk sk) =
      node ((i DY.Libsignal.Refinement.x25519PublicKeySymbol
              [DY.Libsignal.Composed.Refinement.clamp (gamma' i S g sk).bytes]).getD [])
        (DY.DiffieHellman.dhPk sk)
        (DY.DiffieHellman.dhPk (gamma' i S g sk).shape)
        [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeDhPk i)]; rfl

private theorem gamma'_dh_pack_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node ((i DY.Libsignal.Refinement.x25519AgreementSymbol
              [DY.Libsignal.Composed.Refinement.clamp (gamma' i S g x.sk).bytes,
               (gamma' i S g x.pk).bytes]).getD [])
        x.pack
        ({ pk := (gamma' i S g x.pk).shape, sk := (gamma' i S g x.sk).shape } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
        [gamma' i S g x.pk, gamma' i S g x.sk] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeDh i)]; rfl

private theorem gamma'_kdf_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt ikm : DY.Bytes) :
    gamma' i S g (DY.KdfExtract.kdfExtract salt ikm) =
      node (ByteSpecs.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction i)
              (gamma' i S g salt).bytes (gamma' i S g ikm).bytes)
        (DY.KdfExtract.kdfExtract salt ikm)
        (DY.KdfExtract.kdfExtract (gamma' i S g salt).shape (gamma' i S g ikm).shape)
        [gamma' i S g salt, gamma' i S g ikm] := by
  unfold gamma'
  change ({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeKdf i)]; rfl

private theorem gamma'_sym_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k iv m : DY.Bytes) :
    gamma' i S g (DY.SymEnc.symEnc k iv m) =
      node ((i DY.Libsignal.Refinement.aesCbcEncryptSymbol
              [(gamma' i S g m).bytes, (gamma' i S g k).bytes, (gamma' i S g iv).bytes.take 16]).getD [])
        (DY.SymEnc.symEnc k iv m)
        (DY.SymEnc.symEnc (gamma' i S g k).shape (gamma' i S g iv).shape (gamma' i S g m).shape)
        [gamma' i S g k, gamma' i S g iv, gamma' i S g m] := by
  unfold gamma'
  change ({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeSym i)]; rfl

private theorem gamma'_trunc_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a : DY.Bytes) :
    gamma' i S g (DY.Trunc.trunc8 a) =
      node ((gamma' i S g a).bytes.take 8)
        (DY.Trunc.trunc8 a)
        (DY.Trunc.trunc8 (gamma' i S g a).shape)
        [gamma' i S g a] := by
  unfold gamma'
  change ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll concretizeTrunc]; rfl

private theorem gamma'_var_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (DY.Libsignal.Composed.Refinement.variantBytes
              (DY.Libsignal.Refinement.torsionShift i (gamma' i S g x.key).bytes x.torsion)
              x.variation)
        x.pack
        ({ x with key := (gamma' i S g x.key).shape } : DY.X25519.Variant.SubF DY.Bytes).pack
        [gamma' i S g x.key] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeVariant i)]; rfl

private theorem gamma'_kemPk_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    gamma' i S g (DY.PQKem.kemPk sk) =
      opaqueNode (S.kemPk (gamma' i S g sk).bytes) [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.PQKem.Pk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeKemPk S)]; rfl

private theorem gamma'_kemEncap_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma' i S g x.pack =
      if (gamma' i S g x.entropy).bytes.length = 32 then
        node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
                [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes]).getD []).take 1568)
          x.pack
          ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } :
            DY.PQKem.Encap.SubF DY.Bytes).pack
          [gamma' i S g x.pk, gamma' i S g x.entropy]
      else opaqueNode [] [gamma' i S g x.pk, gamma' i S g x.entropy] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeKemEncap i)]; rfl

private theorem gamma'_kemSS_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma' i S g x.pack =
      if (gamma' i S g x.entropy).bytes.length = 32 then
        node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
                [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes]).getD []).drop 1568)
          x.pack
          ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } :
            DY.PQKem.SharedSecret.SubF DY.Bytes).pack
          [gamma' i S g x.pk, gamma' i S g x.entropy]
      else opaqueNode [] [gamma' i S g x.pk, gamma' i S g x.entropy] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeKemSS i S)]; rfl

private theorem gamma'_kemRej_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (S.kemDecap (gamma' i S g x.sk).bytes (gamma' i S g x.cipher).bytes)
        x.pack
        ({ sk := (gamma' i S g x.sk).shape, cipher := (gamma' i S g x.cipher).shape } :
          DY.PQKem.RejKey.SubF DY.Bytes).pack
        [gamma' i S g x.sk, gamma' i S g x.cipher] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeKemRej S)]; rfl

private theorem gamma'_vk_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    gamma' i S g (DY.Signature.vk sk) =
      opaqueNode (S.vk (gamma' i S g sk).bytes) [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.Signature.Vk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeVk S)]; rfl

private theorem gamma'_sign_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sign (gamma' i S g x.sk).bytes (gamma' i S g x.nonce).bytes
        (gamma' i S g x.msg).bytes)
        [gamma' i S g x.sk, gamma' i S g x.nonce, gamma' i S g x.msg] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSign S)]; rfl

private theorem gamma'_spqrInit_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.init (gamma' i S g x.authKey).bytes (gamma' i S g x.params).bytes)
        [gamma' i S g x.authKey, gamma' i S g x.params] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrInit S)]; rfl

private theorem gamma'_spqrSendSt_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sendState (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrSendState S)]; rfl

private theorem gamma'_spqrSendKey_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.sendKey (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrSendKey S)]; rfl

private theorem gamma'_spqrSendMsg_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sendMsg (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrSendMsg S)]; rfl

private theorem gamma'_spqrRecvSt_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.recvState (gamma' i S g x.st).bytes (gamma' i S g x.msg).bytes)
        [gamma' i S g x.st, gamma' i S g x.msg] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrRecvState S)]; rfl

private theorem gamma'_spqrRecvKey_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.recvKey (gamma' i S g x.st).bytes (gamma' i S g x.msg).bytes)
        [gamma' i S g x.st, gamma' i S g x.msg] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrRecvKey S)]; rfl

private theorem gamma'_spqrChainKey_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.chainKey (gamma' i S g x.authKey).bytes (gamma' i S g x.params).bytes
        (gamma' i S g x.idx).bytes)
        [gamma' i S g x.authKey, gamma' i S g x.params, gamma' i S g x.idx] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeSpqrChainKey S)]; rfl

private theorem gamma'_trWire_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma' i S g x.pack =
      let rk := gamma' i S g x.senderRatchetKey
      let ct := gamma' i S g x.ciphertext
      let pq := gamma' i S g x.pqRatchet
      let ev := { x.encodingVariation with
        fields := .extra 6 (.bytes (g.addr x.pack)) 0 0 :: x.encodingVariation.fields }
      node (DY.Libsignal.Refinement.trWireBytes (g.addr x.pack) x.encodingVariation
          { version := x.version.toNat, ratchetKey := rk.bytes, counter := x.counter.toNat,
            previousCounter := x.previousCounter.toNat, ciphertext := ct.bytes } pq.bytes)
        x.pack
        ({ x with senderRatchetKey := rk.shape, ciphertext := ct.shape, pqRatchet := pq.shape,
                  encodingVariation := ev } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
        [rk, ct, pq] := by
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeTrWire g)]; rfl

end GammaPrimeUnfold

private theorem assumedInjective_eq_false_of_proj_none {F : Type → Type}
    [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F] (x : F DY.Bytes)
    (h1 : DY.ALaCarte.SubFunctorTC.proj (f := DY.Random.Random)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h2 : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.DhPk.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h3 : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.Dh.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h4 : DY.ALaCarte.SubFunctorTC.proj (f := DY.KdfExtract.KdfExtract.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h5 : DY.ALaCarte.SubFunctorTC.proj (f := DY.SymEnc.Enc.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h6 : DY.ALaCarte.SubFunctorTC.proj (f := DY.Trunc.Trunc8.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h7 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.Encap.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h8 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.SharedSecret.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    assumedInjectiveKg (DY.BytesView.pack x) = false := by
  unfold assumedInjectiveKg
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x h1,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x h2,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x h3,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x h4,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x h5,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x h6,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x h7,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x h8]
  rfl

theorem assumedInjectiveKg_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false :=
  assumedInjective_eq_false_of_proj_none x

theorem assumedInjectiveKg_concat (l r : DY.Bytes) :
    assumedInjectiveKg (DY.Concat.concat l r) = false :=
  assumedInjective_eq_false_of_proj_none ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes)

theorem assumedInjectiveKg_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false :=
  assumedInjective_eq_false_of_proj_none x

theorem assumedInjectiveKg_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false :=
  assumedInjective_eq_false_of_proj_none x

theorem assumedInjectiveKg_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false :=
  assumedInjective_eq_false_of_proj_none x

private theorem assumedInjective_randTerm_nz (ts n : Nat) (hn : n ≠ 0) :
    assumedInjective (randTerm ts n) = true := by
  unfold assumedInjective randTerm
  rw [DY.BytesView.view_pack]
  simp [hn]

private theorem assumedInjective_dhPk (s : DY.Bytes) :
    assumedInjective (DY.DiffieHellman.dhPk s) = true := by
  unfold assumedInjective
  have hv : (DY.DiffieHellman.dhPk s).view? DY.DiffieHellman.DhPk.SubF = some { sk := s } :=
    DY.BytesView.view_pack ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  rw [hv]; simp

private theorem assumedInjective_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    assumedInjective x.pack = true := by
  unfold assumedInjective
  rw [DY.BytesView.view_pack]; simp

private theorem assumedInjective_dh (a b : DY.Bytes) :
    assumedInjective (DY.DiffieHellman.dh a b) = true := by
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact assumedInjective_dh_pack _
  | some _ => dsimp only; split <;> exact assumedInjective_dh_pack _

private theorem assumedInjective_kdf (s i : DY.Bytes) :
    assumedInjective (DY.KdfExtract.kdfExtract s i) = true := by
  unfold assumedInjective
  have hv : (DY.KdfExtract.kdfExtract s i).view? DY.KdfExtract.KdfExtract.SubF =
      some { salt := s, ikm := i } :=
    DY.BytesView.view_pack ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)
  rw [hv]; simp

private theorem assumedInjective_sym (k iv m : DY.Bytes) :
    assumedInjective (DY.SymEnc.symEnc k iv m) = true := by
  unfold assumedInjective
  have hv : (DY.SymEnc.symEnc k iv m).view? DY.SymEnc.Enc.SubF =
      some { key := k, iv, msg := m } :=
    DY.BytesView.view_pack ({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes)
  rw [hv]; simp

private theorem assumedInjective_trunc (a : DY.Bytes) :
    assumedInjective (DY.Trunc.trunc8 a) = true := by
  unfold assumedInjective
  have hv : (DY.Trunc.trunc8 a).view? DY.Trunc.Trunc8.SubF = some { input := a } :=
    DY.BytesView.view_pack ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes)
  rw [hv]; simp

private theorem assumedInjective_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    assumedInjective x.pack = true := by
  unfold assumedInjective
  rw [DY.BytesView.view_pack]; simp

private theorem assumedInjective_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    assumedInjective x.pack = true := by
  unfold assumedInjective
  rw [DY.BytesView.view_pack]; simp

private theorem assumedInjective_projTerm (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {t : DY.Bytes}
    (hnk : ¬ t.AttackerKnows trN) (hinj : assumedInjectiveKg t = true) :
    assumedInjective (projTerm cfg t) = true := by
  unfold assumedInjectiveKg at hinj
  simp only [Bool.or_eq_true] at hinj
  rcases hinj with (((((((hR | hDP) | hD) | hK) | hS) | hT) | hE) | hSS)
  · cases hv : t.view? DY.Random.Random with
    | none => rw [hv] at hR; cases hR
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Random.Random t
      rw [hv] at hp hR; rw [← hp, projTerm_rand]
      simp only [Option.map_some, Option.getD_some, bne_iff_ne, ne_eq] at hR
      exact assumedInjective_randTerm_nz x.timestamp x.size hR
  · cases hv : t.view? DY.DiffieHellman.DhPk.SubF with
    | none => rw [hv] at hDP; cases hDP
    | some x =>
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF t
      rw [hv] at hp; rw [← hp] at hnk ⊢
      change assumedInjective (projTerm cfg (DY.DiffieHellman.dhPk x.sk)) = true
      rw [projTerm_dhPk]
      split
      · next heq =>
        exfalso; apply hnk
        change (DY.DiffieHellman.dhPk x.sk).AttackerKnows trN
        rw [heq]; exact hExtra.1
      · exact assumedInjective_dhPk _
  · cases hv : t.view? DY.DiffieHellman.Dh.SubF with
    | none => rw [hv] at hD; cases hD
    | some x =>
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.Dh.SubF t
      rw [hv] at hp; rw [← hp, projTerm_dh_pack]
      split
      · split <;> exact assumedInjective_dh _ _
      · exact assumedInjective_dh _ _
  · cases hv : t.view? DY.KdfExtract.KdfExtract.SubF with
    | none => rw [hv] at hK; cases hK
    | some x =>
      have hp := DY.Bytes.pack_view? DY.KdfExtract.KdfExtract.SubF t
      rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm)) = true
      rw [projTerm_kdf]; exact assumedInjective_kdf _ _
  · cases hv : t.view? DY.SymEnc.Enc.SubF with
    | none => rw [hv] at hS; cases hS
    | some x =>
      have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF t
      rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) = true
      rw [projTerm_sym]; exact assumedInjective_sym _ _ _
  · cases hv : t.view? DY.Trunc.Trunc8.SubF with
    | none => rw [hv] at hT; cases hT
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Trunc.Trunc8.SubF t
      rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.Trunc.trunc8 x.input)) = true
      rw [projTerm_trunc]; exact assumedInjective_trunc _
  · cases hv : t.view? DY.PQKem.Encap.SubF with
    | none => rw [hv] at hE; cases hE
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF t
      rw [hv] at hp; rw [← hp, projTerm_kemEncap]; exact assumedInjective_kemEncap _
  · cases hv : t.view? DY.PQKem.SharedSecret.SubF with
    | none => rw [hv] at hSS; cases hSS
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.SharedSecret.SubF t
      rw [hv] at hp; rw [← hp, projTerm_kemSS]; exact assumedInjective_kemSS _

private theorem pack_ne_randTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (ts n : Nat)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Random.Random)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    DY.BytesView.pack x ≠ randTerm ts n :=
  fun heq => DY.BytesView.pack_ne_pack_of_proj_none (F1 := F) (F2 := DY.Random.Random) heq h

private theorem gamma'_shape_eq_rand_imp (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) {ts n : Nat} :
    (gamma' i S g t).shape = randTerm ts n → t = randTerm ts n := by
  refine composedBytes_ind (P := fun u => (gamma' i S g u).shape = randTerm ts n → u = randTerm ts n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x h
    by_cases hs : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by
        cases x; dsimp only at hs; subst hs; rfl
      rw [hx, gamma'_randTerm_zero] at h
      exact absurd h (pack_ne_randTerm _ ts n)
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz i S g _ _ hs] at h
      exact h
  · intro x h; rw [gamma'_lit_eq] at h; exact absurd h (pack_ne_randTerm x ts n)
  · intro x _ _ h; change (gamma' i S g (DY.Concat.concat x.lhs x.rhs)).shape = _ at h
    rw [gamma'_concat_eq] at h
    exact absurd h (pack_ne_randTerm ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF DY.Bytes) ts n)
  · intro x _ h; change (gamma' i S g (DY.DiffieHellman.dhPk x.sk)).shape = _ at h
    rw [gamma'_dhPk_eq] at h
    exact absurd h (pack_ne_randTerm ({ sk := _ } : DY.DiffieHellman.DhPk.SubF DY.Bytes) ts n)
  · intro x _ _ h; rw [gamma'_dh_pack_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; change (gamma' i S g (DY.KdfExtract.kdfExtract x.salt x.ikm)).shape = _ at h
    rw [gamma'_kdf_eq] at h
    exact absurd h (pack_ne_randTerm ({ salt := _, ikm := _ } : DY.KdfExtract.KdfExtract.SubF DY.Bytes) ts n)
  · intro x _ _ _ h; change (gamma' i S g (DY.SymEnc.symEnc x.key x.iv x.msg)).shape = _ at h
    rw [gamma'_sym_eq] at h
    exact absurd h (pack_ne_randTerm ({ key := _, iv := _, msg := _ } : DY.SymEnc.Enc.SubF DY.Bytes) ts n)
  · intro x _ h; change (gamma' i S g (DY.Trunc.trunc8 x.input)).shape = _ at h
    rw [gamma'_trunc_eq] at h
    exact absurd h (pack_ne_randTerm ({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes) ts n)
  · intro x _ h; rw [gamma'_var_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ h; change (gamma' i S g (DY.PQKem.kemPk x.sk)).shape = _ at h
    rw [gamma'_kemPk_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemEncap_eq] at h; split at h <;> exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemSS_eq] at h; split at h <;> exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemRej_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ h; change (gamma' i S g (DY.Signature.vk x.sk)).shape = _ at h
    rw [gamma'_vk_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_sign_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrInit_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendSt_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendMsg_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrRecvSt_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrRecvKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_spqrChainKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_trWire_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)

private theorem memo_entry_self (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) :
    ∀ x ∈ (gamma' i S g t).memo,
      x.2.1 = (gamma' i S g x.1).shape ∧ x.2.2 = (gamma' i S g x.1).bytes := by
  refine composedBytes_ind
    (P := fun u => ∀ x ∈ (gamma' i S g u).memo,
      x.2.1 = (gamma' i S g x.1).shape ∧ x.2.2 = (gamma' i S g x.1).bytes)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x y hy
    by_cases hs : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by
        cases x; dsimp only at hs; subst hs; rfl
      rw [hx, gamma'_randTerm_zero] at hy; cases hy
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz i S g _ _ hs] at hy
      simp only [List.mem_singleton] at hy; subst hy
      rw [gamma'_randTerm_nz i S g _ _ hs]; exact ⟨rfl, rfl⟩
  · intro x y hy
    rw [gamma'_lit_eq] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    rw [gamma'_lit_eq]; exact ⟨rfl, rfl⟩
  · intro x ihl ihr y hy
    change y ∈ (gamma' i S g (DY.Concat.concat x.lhs x.rhs)).memo at hy
    rw [gamma'_concat_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · rw [gamma'_concat_eq]; exact ⟨rfl, rfl⟩
    · exact ihl y h1
    · exact ihr y h2
  · intro x ih y hy
    change y ∈ (gamma' i S g (DY.DiffieHellman.dhPk x.sk)).memo at hy
    rw [gamma'_dhPk_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | h1
    · rw [gamma'_dhPk_eq]; exact ⟨rfl, rfl⟩
    · exact ih y h1
  · intro x ih1 ih2 y hy
    rw [gamma'_dh_pack_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · rw [gamma'_dh_pack_eq]; exact ⟨rfl, rfl⟩
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    change y ∈ (gamma' i S g (DY.KdfExtract.kdfExtract x.salt x.ikm)).memo at hy
    rw [gamma'_kdf_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · rw [gamma'_kdf_eq]; exact ⟨rfl, rfl⟩
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 ih3 y hy
    change y ∈ (gamma' i S g (DY.SymEnc.symEnc x.key x.iv x.msg)).memo at hy
    rw [gamma'_sym_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2 | h3
    · rw [gamma'_sym_eq]; exact ⟨rfl, rfl⟩
    · exact ih1 y h1
    · exact ih2 y h2
    · exact ih3 y h3
  · intro x ih y hy
    change y ∈ (gamma' i S g (DY.Trunc.trunc8 x.input)).memo at hy
    rw [gamma'_trunc_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | h1
    · rw [gamma'_trunc_eq]; exact ⟨rfl, rfl⟩
    · exact ih y h1
  · intro x ih y hy
    rw [gamma'_var_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | h1
    · rw [gamma'_var_eq]; exact ⟨rfl, rfl⟩
    · exact ih y h1
  · intro x ih y hy
    change y ∈ (gamma' i S g (DY.PQKem.kemPk x.sk)).memo at hy
    rw [gamma'_kemPk_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact ih y hy
  · intro x ih1 ih2 y hy
    rw [gamma'_kemEncap_eq] at hy
    split at hy
    · next h32 =>
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · rw [gamma'_kemEncap_eq]; simp only [h32, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · exact ih1 y h1
      · exact ih2 y h2
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with h1 | h2
      · exact ih1 y h1
      · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_kemSS_eq] at hy
    split at hy
    · next h32 =>
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · rw [gamma'_kemSS_eq]; simp only [h32, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · exact ih1 y h1
      · exact ih2 y h2
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with h1 | h2
      · exact ih1 y h1
      · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_kemRej_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · rw [gamma'_kemRej_eq]; exact ⟨rfl, rfl⟩
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih y hy
    change y ∈ (gamma' i S g (DY.Signature.vk x.sk)).memo at hy
    rw [gamma'_vk_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact ih y hy
  · intro x ih1 ih2 ih3 y hy
    rw [gamma'_sign_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2 | h3
    · exact ih1 y h1
    · exact ih2 y h2
    · exact ih3 y h3
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrInit_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrSendSt_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrSendKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrSendMsg_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrRecvSt_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 y hy
    rw [gamma'_spqrRecvKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact ih1 y h1
    · exact ih2 y h2
  · intro x ih1 ih2 ih3 y hy
    rw [gamma'_spqrChainKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2 | h3
    · exact ih1 y h1
    · exact ih2 y h2
    · exact ih3 y h3
  · intro x ih1 ih2 ih3 y hy
    rw [gamma'_trWire_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2 | h3
    · rw [gamma'_trWire_eq]; exact ⟨rfl, rfl⟩
    · exact ih1 y h1
    · exact ih2 y h2
    · exact ih3 y h3

/-! ### `Comparse` Serialization Memo Decomposition (`TRState` and `PQXDHState`) -/

private theorem concatPrefixes_memo_sub (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    ∀ (xs : List DY.Bytes) (s : DY.Bytes) {r : DY.Bytes},
      r ∈ s :: xs →
      ∀ y ∈ (gamma' i S g r).memo,
        y ∈ (gamma' i S g (Comparse.concatPrefixes xs s)).memo
  | [], s, r, hr, y, hy => by
    rw [concatPrefixes_nil]
    simp only [List.mem_singleton] at hr; subst hr; exact hy
  | x :: xs, s, r, hr, y, hy => by
    rw [concatPrefixes_cons, gamma'_concat_eq]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append]
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hrest
    · exact Or.inr (Or.inr (concatPrefixes_memo_sub i S g xs r (List.mem_cons_self ..) y hy))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (concatPrefixes_memo_sub i S g xs s (List.mem_cons_of_mem _ hrest) y hy))

private theorem concatPrefixes_memo_elim (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    ∀ (xs : List DY.Bytes) (s : DY.Bytes) {y : DY.Bytes × DY.Bytes × HwBytes},
      y ∈ (gamma' i S g (Comparse.concatPrefixes xs s)).memo →
      assumedInjectiveKg y.1 = true →
      ∃ r ∈ s :: xs, y ∈ (gamma' i S g r).memo
  | [], s, y, hy, _ => by
    rw [concatPrefixes_nil] at hy
    exact ⟨s, List.mem_cons_self .., hy⟩
  | x :: xs, s, y, hy, hinj => by
    rw [concatPrefixes_cons, gamma'_concat_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · rw [assumedInjectiveKg_concat] at hinj; cases hinj
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
    · obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim i S g xs s h2 hinj
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hrest
      · exact ⟨r, List.mem_cons_self .., hyr⟩
      · exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hyr⟩

private theorem literalToBytes_memo_not_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (bs : ByteArray) {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' i S g (DY.Literal.literalToBytes bs)).memo)
    (hinj : assumedInjectiveKg y.1 = true) : False := by
  change y ∈ (gamma' i S g ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_lit_eq] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy
  rw [assumedInjectiveKg_lit] at hinj; cases hinj

private theorem bool_serialize_no_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : Bool) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.bool.serialize b : List DY.Bytes))
    {y : DY.Bytes × DY.Bytes × HwBytes} (hy : y ∈ (gamma' i S g r).memo)
    (hinj : assumedInjectiveKg y.1 = true) : False := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hr
  subst hr
  exact literalToBytes_memo_not_inj i S g ba hy hinj

private theorem slowNat_serialize_no_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    ∀ (n : Nat) {r : DY.Bytes},
      r ∈ (Comparse.NonExtensibleMessageFormat.slowNat.serialize n : List DY.Bytes) →
      ∀ {y : DY.Bytes × DY.Bytes × HwBytes}, y ∈ (gamma' i S g r).memo →
        assumedInjectiveKg y.1 = true → False
  | 0, r, hr, _, hy, hinj => by
    rw [slowNat_serialize_zero] at hr
    exact bool_serialize_no_inj i S g false hr hy hinj
  | n + 1, r, hr, _, hy, hinj => by
    rw [slowNat_serialize_succ] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact bool_serialize_no_inj i S g true h1 hy hinj
    · exact slowNat_serialize_no_inj i S g n h2 hy hinj

private theorem uint32_serialize_no_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (u : UInt32) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.uint32.serialize u : List DY.Bytes))
    {y : DY.Bytes × DY.Bytes × HwBytes} (hy : y ∈ (gamma' i S g r).memo)
    (hinj : assumedInjectiveKg y.1 = true) : False := by
  obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
  rw [hser, List.mem_singleton] at hr
  subst hr
  exact literalToBytes_memo_not_inj i S g ba hy hinj

private theorem slowString_serialize_no_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (s : String) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.slowString.serialize s : List DY.Bytes))
    {y : DY.Bytes × DY.Bytes × HwBytes} (hy : y ∈ (gamma' i S g r).memo)
    (hinj : assumedInjectiveKg y.1 = true) : False := by
  rw [slowString_serialize_eq] at hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact slowNat_serialize_no_inj i S g _ h1 hy hinj
  · simp only [List.mem_singleton] at h2; subst h2
    exact literalToBytes_memo_not_inj i S g _ hy hinj

@[expose] def trStateFields (st : TRState) : List DY.Bytes :=
  [st.myIk, st.peerIk, st.rk, st.dhs, st.cks, st.sid, st.spqr] ++
    st.recv.flatMap fun c => [c.ratchetKey, c.chainKey]

private theorem serialize_recvList_eq :
    ∀ (cs : List RecvChain),
      (Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs =
      Comparse.concatPrefixes
        (cs.flatMap (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize)
        (DY.Literal.literalToBytes ByteArray.empty)
  | [] => by rw [recvList_serialize_nil, List.flatMap_nil, concatPrefixes_nil]
  | c :: cs => by
    rw [recvList_serialize_cons, serialize_recvList_eq cs, List.flatMap_cons,
      ← concatPrefixes_append_eq]

private theorem serialize_localTR_eq_concatPrefixes (ls : DY.PersistentLocalState.LocalState TRState) :
    (DY.Comparse.serialize ls : DY.Bytes) =
      Comparse.concatPrefixes
        (Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
         Comparse.NonExtensibleMessageFormat.slowString.serialize ls.state.peer ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.myIk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.peerIk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.rk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.dhs ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.cks ++
         Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.ns ++
         Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.pn ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.sid ++
         Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.initiator ++
         Comparse.NonExtensibleMessageFormat.slowNat.serialize ls.state.rIdx ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.spqr ++
         ls.state.recv.flatMap (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize)
        (DY.Literal.literalToBytes ByteArray.empty) := by
  rw [serialize_local_tr_eq_bridge ls, serialize_recvList_eq, concatPrefixes_append_eq]
  simp only [List.append_assoc]

theorem serialize_localTR_memo_fields (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState)
    {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo)
    (hinj : assumedInjectiveKg y.1 = true) :
    ∃ f ∈ trStateFields ls.state, y ∈ (gamma' i S g f).memo := by
  rw [serialize_localTR_eq_concatPrefixes] at hy
  obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim i S g _ _ hy hinj
  rcases List.mem_cons.mp hr with rfl | hr
  · exact False.elim (literalToBytes_memo_not_inj i S g ByteArray.empty hyr hinj)
  · have hsb : ∀ b : DY.Bytes,
        r ∈ (Comparse.NonExtensibleMessageFormat.slowBytes.serialize b : List DY.Bytes) →
        r = b := by
      intro b hrb
      rw [slowBytes_serialize_eq] at hrb
      rcases List.mem_append.mp hrb with hnat | hmem
      · exact False.elim (slowNat_serialize_no_inj i S g _ hnat hyr hinj)
      · exact List.mem_singleton.mp hmem
    simp only [List.mem_append] at hr
    rcases hr with (((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
    · exact False.elim (slowString_serialize_no_inj i S g _ h1 hyr hinj)
    · exact False.elim (slowString_serialize_no_inj i S g _ h2 hyr hinj)
    · rw [hsb _ h3] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · rw [hsb _ h4] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · rw [hsb _ h5] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · rw [hsb _ h6] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · rw [hsb _ h7] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · exact False.elim (uint32_serialize_no_inj i S g _ h8 hyr hinj)
    · exact False.elim (uint32_serialize_no_inj i S g _ h9 hyr hinj)
    · rw [hsb _ h10] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · exact False.elim (bool_serialize_no_inj i S g _ h11 hyr hinj)
    · exact False.elim (slowNat_serialize_no_inj i S g _ h12 hyr hinj)
    · rw [hsb _ h13] at hyr; exact ⟨_, by simp [trStateFields], hyr⟩
    · obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp h14
      rw [recvChain_serialize_eq] at hrc
      simp only [List.mem_append] at hrc
      rcases hrc with hck1 | hck2 | hck3 | hck4
      · rw [hsb _ hck1] at hyr
        exact ⟨c.ratchetKey, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩), hyr⟩
      · rw [hsb _ hck2] at hyr
        exact ⟨c.chainKey, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩), hyr⟩
      · exact False.elim (uint32_serialize_no_inj i S g _ hck3 hyr hinj)
      · exact False.elim (slowNat_serialize_no_inj i S g _ hck4 hyr hinj)

theorem serialize_localTR_field_memo_sub (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState)
    {f : DY.Bytes} (hf : f ∈ trStateFields ls.state) :
    ∀ y ∈ (gamma' i S g f).memo, y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo := by
  intro y hy
  rw [serialize_localTR_eq_concatPrefixes]
  refine concatPrefixes_memo_sub i S g _ _ ?_ y hy
  refine List.mem_cons_of_mem _ ?_
  have hsb_mem : ∀ b : DY.Bytes,
      b ∈ (Comparse.NonExtensibleMessageFormat.slowBytes.serialize b : List DY.Bytes) := fun b => by
    rw [slowBytes_serialize_eq]; exact List.mem_append_right _ (List.mem_singleton_self b)
  rcases List.mem_append.mp hf with hbase | hrecv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hsb_mem]
  · obtain ⟨c, hc, hcf⟩ := List.mem_flatMap.mp hrecv
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
    rw [recvChain_serialize_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl <;> simp [hsb_mem]

theorem serialize_pqxdh_memo_elim (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo)
    (hinj : assumedInjectiveKg y.1 = true) :
    y ∈ (gamma' i S g ls.state.sk).memo := by
  rw [serialize_local_pqxdh_eq_bridge ls] at hy
  obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim i S g _ _ hy hinj
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hyr
  · simp only [List.mem_append] at hr
    rcases hr with h1 | h2 | h3
    · exact False.elim (slowString_serialize_no_inj i S g _ h1 hyr hinj)
    · exact False.elim (bool_serialize_no_inj i S g _ h2 hyr hinj)
    · exact False.elim (bool_serialize_no_inj i S g _ h3 hyr hinj)

/-! ## 3. `MemoProjectsToPrefix` Core Lemmas -/

private def IsSendColEntry (trN : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  assumedInjectiveKg x.1 = true ∧
  ¬ x.1.AttackerKnows trN ∧
  x.2.2.length ≠ 32 ∧
  x.2.2.length ≠ 64

private def MemoProjectsToPrefix (cfg : ProjCfg) (r0 : ProtocolSetup)
    (trN tr0 : ExecTrace) (vis0 : List VisEntry) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' cfg.interp cfg.SN cfg.gN t).memo,
    IsSendColEntry trN x →
    SafeTerm cfg x.1 ∧
    termDepth x.1 ≤ cfg.M ∧
    FillAllowed cfg (·.AttackerKnows trN) x.1 ∧
    (projTerm cfg x.1,
      (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.1)).shape,
      x.2.2) ∈
      (prefixTerms r0 tr0 vis0).flatMap fun w =>
        (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo

private theorem randTerm_memoProjects_of_len (cfg : ProjCfg) (r0 : ProtocolSetup)
    (trN tr0 : ExecTrace) (vis0 : List VisEntry) {ts n : Nat}
    (hlen : n = 0 ∨ (cfg.gN.σ ts n).length = 32 ∨ (cfg.gN.σ ts n).length = 64) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (randTerm ts n) := by
  intro x hx hcol
  rcases hlen with rfl | h32 | h64
  · rw [gamma'_randTerm_zero] at hx; cases hx
  · by_cases hn : n = 0
    · subst hn; rw [gamma'_randTerm_zero] at hx; cases hx
    · rw [gamma'_randTerm_nz _ _ _ _ _ hn] at hx
      simp only [List.mem_singleton] at hx; subst hx
      exact absurd h32 hcol.2.2.1
  · by_cases hn : n = 0
    · subst hn; rw [gamma'_randTerm_zero] at hx; cases hx
    · rw [gamma'_randTerm_nz _ _ _ _ _ hn] at hx
      simp only [List.mem_singleton] at hx; subst hx
      exact absurd h64 hcol.2.2.2

private theorem lit_memoProjects (cfg : ProjCfg) (r0 : ProtocolSetup)
    (trN tr0 : ExecTrace) (vis0 : List VisEntry) (x : DY.Literal.Literal.SubF DY.Bytes) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 x.pack := by
  intro y hy hcol
  exact False.elim (literalToBytes_memo_not_inj _ _ _ x.lit hy hcol.1)

private theorem concat_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {l r : DY.Bytes}
    (hl : MemoProjectsToPrefix cfg r0 trN tr0 vis0 l)
    (hr : MemoProjectsToPrefix cfg r0 trN tr0 vis0 r) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Concat.concat l r) := by
  intro y hy hcol
  rw [gamma'_concat_eq] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_concat] at this; cases this
  · exact hl y h1 hcol
  · exact hr y h2 hcol

private theorem dhPk_memoProjects_of_sk {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) {sk : DY.Bytes}
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.DiffieHellman.dhPk sk) := by
  intro y hy hcol
  rw [gamma'_dhPk_eq] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact absurd (hc.1.x25519_public_key_length _) hcol.2.2.1
  · exact hsk y h1 hcol

private theorem kemPk_memoProjects_of_sk {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {sk : DY.Bytes}
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.PQKem.kemPk sk) := by
  intro y hy hcol
  rw [gamma'_kemPk_eq] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hsk y hy hcol

private theorem vk_memoProjects_of_sk {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {sk : DY.Bytes}
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Signature.vk sk) := by
  intro y hy hcol
  rw [gamma'_vk_eq] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hsk y hy hcol

private theorem sign_memoProjects_of_args {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {sk nonce msg : DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 nonce)
    (h3 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Signature.sign sk nonce msg) := by
  intro y hy hcol
  change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
    ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_sign_eq] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hy
  rcases hy with ha | hb | hc'
  · exact h1 y ha hcol
  · exact h2 y hb hcol
  · exact h3 y hc' hcol

private theorem projHyps_setup_rand_lens {cfg : ProjCfg} (h : ProjHyps cfg) :
    (cfg.gN.σ 0 32).length = 32 ∧
    (cfg.gN.σ 5 32).length = 32 ∧
    (cfg.gN.σ 10 32).length = 32 ∧
    (cfg.gN.σ 11 64).length = 64 ∧
    (cfg.gN.σ 16 64).length = 64 ∧
    (cfg.gN.σ 17 64).length = 64 ∧
    (cfg.gN.σ cfg.baseA 32).length = 32 ∧
    (cfg.gN.σ (cfg.baseA + 1) 64).length = 64 ∧
    (cfg.gN.σ (cfg.baseA + 6) 64).length = 64 ∧
    (cfg.gN.σ (cfg.baseA + 7) 64).length = 64 ∧
    (cfg.w.withOpk = true →
      (cfg.gN.σ 22 32).length = 32 ∧
      (cfg.gN.σ 26 64).length = 64 ∧
      (cfg.gN.σ 27 64).length = 64) := by
  have hcl : ∀ xs : HwBytes, xs.length = 32 → (DY.Libsignal.Composed.Refinement.clamp xs).length = 32 := by
    intro xs hxs; simp [DY.Libsignal.Composed.Refinement.clamp, hxs]
  have hsl : ∀ (xs : HwBytes) (off k : Nat), off + k ≤ xs.length →
      (DY.Libsignal.Refinement.slice xs off k).length = k := by
    intro xs off k hle
    simp only [DY.Libsignal.Refinement.slice, List.length_take, List.length_drop]
    omega
  have hst : ∀ (xs : HwBytes) (off k : Nat),
      (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes xs off k).length = k := by
    intro xs off k; simp [DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]
  have hr := setupRandomsAtN_eq cfg.ks h.hNe h.hnA h.hnB
  have hlenA : cfg.ks.coinsA.length = 452 := by
    rw [h.hcoinsA, keygenCoinsLen, h.hnA]
  have hlenB : cfg.ks.coinsB.length = 452 + 352 * (if cfg.w.withOpk then 1 else 0) := by
    rw [h.hcoinsB, keygenCoinsLen, h.hnB]
  have hB452 : 452 ≤ cfg.ks.coinsB.length := by rw [hlenB]; omega
  cases hw : cfg.w.withOpk <;> simp only [hw, ProjCfg.baseA, Bool.false_eq_true, ↓reduceIte] at hr hlenB ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 0 32 (by omega))
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 0 32 (by omega))
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 36 32 (by omega))
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; exact hsl _ 68 64 (by omega)
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; exact hst _ 132 64
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; exact hsl _ 388 64 (by omega)
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, Bool.false_eq_true, ↓reduceIte]
      exact hcl _ (hsl _ 36 32 (by omega))
    · rw [h.hgσ (23, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, Bool.false_eq_true, ↓reduceIte]
      exact hsl _ 68 64 (by omega)
    · rw [h.hgσ (28, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, Bool.false_eq_true, ↓reduceIte]
      exact hst _ 132 64
    · rw [h.hgσ (29, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, Bool.false_eq_true, ↓reduceIte]
      exact hsl _ 388 64 (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 0 32 (by omega))
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 0 32 (by omega))
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; exact hcl _ (hsl _ 36 32 (by omega))
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; exact hsl _ 68 64 (by omega)
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; exact hst _ 132 64
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; exact hsl _ 388 64 (by omega)
    · rw [h.hgσ (32, 32) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hcl _ (hsl _ 36 32 (by omega))
    · rw [h.hgσ (33, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hsl _ 68 64 (by omega)
    · rw [h.hgσ (38, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hst _ 132 64
    · rw [h.hgσ (39, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hsl _ 388 64 (by omega)
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hcl _ (hsl _ 452 32 (by omega))
    · rw [h.hgσ (26, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hst _ (452 + 32) 64
    · rw [h.hgσ (27, 64) (by rw [hr]; simp)]
      simp only [KeygenSetup.fresh, h.hnB, hw, ↓reduceIte]
      exact hsl _ (452 + 288) 64 (by omega)

/-- Core structural projection theorem: if `t` is safe, depth-bounded, `FillAllowed` on `tr_k ≤ trN`,
all `AttackerKnows tr_k` terms satisfy `MemoProjectsToPrefix`, and every non-len-32/64 memo entry
of `projTerm cfg t` lies in `prefixTerms r0 tr0 vis0`, then `MemoProjectsToPrefix` holds for `t`. -/
private theorem memoProjects_of_projMemo {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp)
    (hHyps : ProjHyps cfg)
    (hle : tr_k ≤ trN)
    (hFill : ∀ u, u.AttackerKnows tr_k → MemoProjectsToPrefix cfg r0 trN tr0 vis0 u)
    (t : DY.Bytes) :
    (∀ y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg t)).memo,
      y.2.2.length ≠ 32 → y.2.2.length ≠ 64 →
      y ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
        (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo) →
    SafeTerm cfg t →
    termDepth t ≤ cfg.M →
    FillAllowed cfg (·.AttackerKnows tr_k) t →
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 t := by
  have hrl := projHyps_setup_rand_lens hHyps
  have hc' : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli cfg.interp' :=
    patchInterpForKeygen_externContracts hc
  have hFillMono : ∀ u, FillAllowed cfg (·.AttackerKnows tr_k) u →
      FillAllowed cfg (·.AttackerKnows trN) u :=
    fun u hu => fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ tr_k trN hle hk) u hu
  refine composedBytes_ind
    (P := fun u =>
      (∀ y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg u)).memo,
        y.2.2.length ≠ 32 → y.2.2.length ≠ 64 →
        y ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo) →
      SafeTerm cfg u →
      termDepth u ≤ cfg.M →
      FillAllowed cfg (·.AttackerKnows tr_k) u →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · -- 1. Random
    intro x hSub hs hd hf y hy hcol
    by_cases hsz : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by
        cases x; dsimp only at hsz; subst hsz; rfl
      rw [hx, gamma'_randTerm_zero] at hy; cases hy
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz _ _ _ _ _ hsz] at hy
      simp only [List.mem_singleton] at hy; subst hy
      have hgam : gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg (randTerm x.timestamp x.size)) =
          gamma cfg.interp cfg.SN cfg.gN (randTerm x.timestamp x.size) :=
        gamma_projTerm cfg hHyps (randTerm x.timestamp x.size) hs hd
      have hpt : projTerm cfg (randTerm x.timestamp x.size) = randTerm x.timestamp x.size :=
        projTerm_randTerm cfg x.timestamp x.size
      rw [hpt] at hgam
      have hbytes0 : (projGhost cfg).σ x.timestamp x.size = cfg.gN.σ x.timestamp x.size := by
        unfold gamma at hgam
        rw [gamma'_randTerm_nz _ _ _ _ _ hsz, gamma'_randTerm_nz _ _ _ _ _ hsz] at hgam
        exact hgam
      refine ⟨hs, hd, hFillMono _ hf, ?_⟩
      exact hSub _ (by
        change _ ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (projTerm cfg (randTerm x.timestamp x.size))).memo
        rw [hpt, gamma'_randTerm_nz _ _ _ _ _ hsz, hbytes0]
        exact List.mem_singleton_self _) hcol.2.2.1 hcol.2.2.2
  · -- 2. Literal
    intro x _ _ _ _
    exact lit_memoProjects cfg r0 trN tr0 vis0 x
  · -- 3. Concat
    intro x ihl ihr hSub hs hd hf
    have hs' := (safeTerm_concat cfg x.lhs x.rhs).mp hs
    have hd' : termDepth x.lhs ≤ cfg.M ∧ termDepth x.rhs ≤ cfg.M := by
      have : termDepth (DY.Concat.concat x.lhs x.rhs) = 1 + max (termDepth x.lhs) (termDepth x.rhs) :=
        termDepth_concat x.lhs x.rhs
      change termDepth (DY.Concat.concat x.lhs x.rhs) ≤ cfg.M at hd
      omega
    have hf' := (fillAllowed_concat cfg _ x.lhs x.rhs).mp hf
    have hSub' : ∀ y, (y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.lhs)).memo ∨
        y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.rhs)).memo) →
        y.2.2.length ≠ 32 → y.2.2.length ≠ 64 →
        y ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
      intro y hy h32 h64
      apply hSub y _ h32 h64
      change y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.Concat.concat x.lhs x.rhs))).memo
      rw [projTerm_concat, gamma'_concat_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr hy
    exact concat_memoProjects
      (ihl (fun y hy => hSub' y (Or.inl hy)) hs'.1 hd'.1 hf'.1)
      (ihr (fun y hy => hSub' y (Or.inr hy)) hs'.2 hd'.2 hf'.2)
  · -- 4. DhPk
    intro x ih hSub hs hd hf
    apply dhPk_memoProjects_of_sk hc
    by_cases hba : x.sk = randTerm cfg.baseA 32
    · rw [hba]
      exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.2.2.2.2.1))
    · have hs' : SafeTerm cfg x.sk := by
        rcases (safeTerm_dhPk cfg x.sk).mp hs with heq | hok
        · exact absurd heq hba
        · exact hok
      have hd' : termDepth x.sk ≤ cfg.M := by
        change termDepth (DY.DiffieHellman.dhPk x.sk) ≤ cfg.M at hd
        rw [termDepth_dhPk] at hd; omega
      have hf' : FillAllowed cfg (·.AttackerKnows tr_k) x.sk := (fillAllowed_dhPk cfg _ x.sk).mp hf
      refine ih (fun y hy h32 h64 => hSub y ?_ h32 h64) hs' hd' hf'
      change y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.DiffieHellman.dhPk x.sk))).memo
      rw [projTerm_dhPk]; simp only [hba, ↓reduceIte]
      rw [gamma'_dhPk_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
      exact Or.inr hy
  · -- 5. Dh
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_dh_pack_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
    · have hd' : termDepth x.pk ≤ cfg.M ∧ termDepth x.sk ≤ cfg.M := by
        rw [termDepth_dh_pack] at hd; omega
      have hf' := (fillAllowed_dh_pack cfg _ x).mp hf
      rcases ((safeTerm_dh_pack cfg x).mp hs).2 with ⟨hsk_ba, s, hpk_eq, hspk, hs_ne⟩ | ⟨hspk, hssk⟩
      · -- `x.sk = randTerm cfg.baseA 32`, `x.pk = dhPk s`, `projTerm x.pack = dh cfg.tSpkA (projTerm s)`
        have hSub_pk : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pk)).memo,
            z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
            z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
              (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
          intro z hz h32 h64
          rw [hpk_eq, projTerm_dhPk] at hz
          simp only [hs_ne, ↓reduceIte] at hz
          rw [gamma'_dhPk_eq] at hz
          simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
          rcases hz with rfl | hzs
          · exact absurd (hc'.1.x25519_public_key_length _) h32
          · apply hSub z _ h32 h64
            rw [projTerm_dh_pack]
            simp only [hsk_ba, ↓reduceIte, hpk_eq]
            change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
              (match (({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).view?
                  DY.DiffieHellman.DhPk.SubF with
                | some { sk := s' } => DY.DiffieHellman.dh cfg.tSpkA (projTerm cfg s')
                | none => _)).memo
            rw [DY.BytesView.view_pack]
            have hvt : cfg.tSpkA.view? DY.DiffieHellman.DhPk.SubF = none :=
              BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd.tagTerm_view?_none
                DY.DiffieHellman.DhPk.SubF _ _ _
            simp only [DY.DiffieHellman.dh, hvt]
            rw [gamma'_dh_pack_eq]
            simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr hzs)
        exact ih1 hSub_pk hspk hd'.1 hf'.1 y h1 hcol
      · have hne_ba : x.sk ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hssk
        have hSub_pk : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pk)).memo,
            z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
            z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
              (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
          intro z hz h32 h64
          have hdh_eq : projTerm cfg x.pack =
              DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
            rw [projTerm_dh_pack]; simp only [hne_ba, ↓reduceIte]
          cases hvp : (projTerm cfg x.pk).view? DY.DiffieHellman.DhPk.SubF with
          | none =>
            apply hSub z _ h32 h64
            rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp]
            rw [gamma'_dh_pack_eq]
            simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl hz)
          | some sp =>
            have hpk0 := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (projTerm cfg x.pk)
            rw [hvp] at hpk0
            by_cases hle' : projTerm cfg x.sk ≤ sp.sk
            · apply hSub z _ h32 h64
              rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
              rw [gamma'_dh_pack_eq]
              simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_cons, List.mem_append]
              cases sp with | mk spsk =>
              dsimp only at hpk0 ⊢
              exact Or.inr (Or.inl (by
                change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
                  (DY.BytesView.pack ({ sk := spsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes))).memo
                rw [hpk0]; exact hz))
            · rw [← hpk0] at hz
              change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
                (DY.DiffieHellman.dhPk sp.sk)).memo at hz
              rw [gamma'_dhPk_eq] at hz
              simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_cons] at hz
              rcases hz with rfl | hzsp
              · exact absurd (hc'.1.x25519_public_key_length _) h32
              · apply hSub z _ h32 h64
                rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
                rw [gamma'_dh_pack_eq]
                simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_cons, List.mem_append]
                exact Or.inr (Or.inr hzsp)
        exact ih1 hSub_pk hspk hd'.1 hf'.1 y h1 hcol
    · have hd' : termDepth x.pk ≤ cfg.M ∧ termDepth x.sk ≤ cfg.M := by
        rw [termDepth_dh_pack] at hd; omega
      have hf' := (fillAllowed_dh_pack cfg _ x).mp hf
      rcases ((safeTerm_dh_pack cfg x).mp hs).2 with ⟨hsk_ba, _⟩ | ⟨_, hssk⟩
      · rw [hsk_ba] at h2
        exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0
          (Or.inr (Or.inl hrl.2.2.2.2.2.2.1)) y h2 hcol
      · have hne_ba : x.sk ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hssk
        have hSub_sk : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.sk)).memo,
            z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
            z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
              (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
          intro z hz h32 h64
          have hdh_eq : projTerm cfg x.pack =
              DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
            rw [projTerm_dh_pack]; simp only [hne_ba, ↓reduceIte]
          apply hSub z _ h32 h64
          rw [hdh_eq]
          cases hvp : (projTerm cfg x.pk).view? DY.DiffieHellman.DhPk.SubF with
          | none =>
            simp only [DY.DiffieHellman.dh, hvp]
            rw [gamma'_dh_pack_eq]
            simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr hz)
          | some sp =>
            by_cases hle' : projTerm cfg x.sk ≤ sp.sk
            · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
              rw [gamma'_dh_pack_eq]
              simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr hz)
            · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
              rw [gamma'_dh_pack_eq]
              simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_cons, List.mem_append]
              refine Or.inr (Or.inl ?_)
              change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
                (DY.DiffieHellman.dhPk (projTerm cfg x.sk))).memo
              rw [gamma'_dhPk_eq]
              simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
              exact Or.inr hz
        exact ih2 hSub_sk hssk hd'.2 hf'.2 y h2 hcol
  · -- 6. KdfExtract
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.KdfExtract.kdfExtract x.salt x.ikm)).memo at hy
    rw [gamma'_kdf_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · exact absurd (length_hmacWith_32 _ _ _) hcol.2.2.1
    · have hs' := (safeTerm_kdf cfg x.salt x.ikm).mp hs
      have hd' : termDepth x.salt ≤ cfg.M := by
        change termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm) ≤ cfg.M at hd
        rw [termDepth_kdf] at hd; omega
      have hf' := (fillAllowed_kdf cfg _ x.salt x.ikm).mp hf
      refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd' hf'.1 y h1 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm))).memo
      rw [projTerm_kdf, gamma'_kdf_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hz)
    · have hs' := (safeTerm_kdf cfg x.salt x.ikm).mp hs
      have hd' : termDepth x.ikm ≤ cfg.M := by
        change termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm) ≤ cfg.M at hd
        rw [termDepth_kdf] at hd; omega
      have hf' := (fillAllowed_kdf cfg _ x.salt x.ikm).mp hf
      refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd' hf'.2 y h2 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm))).memo
      rw [projTerm_kdf, gamma'_kdf_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hz)
  · -- 7. SymEnc
    intro x ih1 ih2 ih3 hSub hs hd hf y hy hcol
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.SymEnc.symEnc x.key x.iv x.msg)).memo at hy
    rw [gamma'_sym_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    have hs' := (safeTerm_sym cfg x.key x.iv x.msg).mp hs
    have hd' : termDepth x.key ≤ cfg.M ∧ termDepth x.iv ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hd
      rw [termDepth_sym] at hd; omega
    have hf' := (fillAllowed_sym cfg _ x.key x.iv x.msg).mp hf
    rcases hy with rfl | h1 | h2 | h3
    · refine ⟨hs, hd, hFillMono _ hf, ?_⟩
      have hgam : gamma cfg.interp' cfg.S0 (projGhost cfg)
          (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) =
          gamma cfg.interp cfg.SN cfg.gN (DY.SymEnc.symEnc x.key x.iv x.msg) :=
        gamma_projTerm cfg hHyps _ hs hd
      have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (DY.SymEnc.symEnc (projTerm cfg x.key) (projTerm cfg x.iv) (projTerm cfg x.msg))).bytes =
          (gamma' cfg.interp cfg.SN cfg.gN (DY.SymEnc.symEnc x.key x.iv x.msg)).bytes := by
        simpa [gamma, projTerm_sym] using hgam
      rw [gamma'_sym_eq, gamma'_sym_eq] at hb
      simp only [node] at hb
      exact hSub _ (by
        change _ ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))).memo
        rw [projTerm_sym, gamma'_sym_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
        left; rw [hb]) hcol.2.2.1 hcol.2.2.2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))).memo
      rw [projTerm_sym, gamma'_sym_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hz)
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))).memo
      rw [projTerm_sym, gamma'_sym_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inl hz))
    · refine ih3 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))).memo
      rw [projTerm_sym, gamma'_sym_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr hz))
  · -- 8. Trunc8
    intro x ih hSub hs hd hf y hy hcol
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.Trunc.trunc8 x.input)).memo at hy
    rw [gamma'_trunc_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    have hs' := (safeTerm_trunc cfg x.input).mp hs
    have hd' : termDepth x.input ≤ cfg.M := by
      change termDepth (DY.Trunc.trunc8 x.input) ≤ cfg.M at hd
      rw [termDepth_trunc] at hd; omega
    have hf' := (fillAllowed_trunc cfg _ x.input).mp hf
    rcases hy with rfl | h1
    · refine ⟨hs, hd, hFillMono _ hf, ?_⟩
      have hgam : gamma cfg.interp' cfg.S0 (projGhost cfg)
          (projTerm cfg (DY.Trunc.trunc8 x.input)) =
          gamma cfg.interp cfg.SN cfg.gN (DY.Trunc.trunc8 x.input) :=
        gamma_projTerm cfg hHyps _ hs hd
      have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (DY.Trunc.trunc8 (projTerm cfg x.input))).bytes =
          (gamma' cfg.interp cfg.SN cfg.gN (DY.Trunc.trunc8 x.input)).bytes := by
        simpa [gamma, projTerm_trunc] using hgam
      rw [gamma'_trunc_eq, gamma'_trunc_eq] at hb
      simp only [node] at hb
      exact hSub _ (by
        change _ ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (projTerm cfg (DY.Trunc.trunc8 x.input))).memo
        rw [projTerm_trunc, gamma'_trunc_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
        left; rw [hb]) hcol.2.2.1 hcol.2.2.2
    · refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) hs' hd' hf' y h1 hcol
      change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
        (projTerm cfg (DY.Trunc.trunc8 x.input))).memo
      rw [projTerm_trunc, gamma'_trunc_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
      exact Or.inr hz
  · -- 9. Variant
    intro x ih hSub hs hd hf y hy hcol
    rw [gamma'_var_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | h1
    · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_var] at this; cases this
    · have hs' := (safeTerm_var cfg x).mp hs
      have hd' : termDepth x.key ≤ cfg.M := by rw [termDepth_var] at hd; omega
      have hf' := (fillAllowed_var cfg _ x).mp hf
      refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) hs' hd' hf' y h1 hcol
      rw [projTerm_var, gamma'_var_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
      exact Or.inr hz
  · -- 10. KemPk
    intro x ih hSub hs hd hf
    by_cases h16 : x.sk = randTerm 16 64
    · apply kemPk_memoProjects_of_sk; rw [h16]
      exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.1))
    · by_cases ha6 : x.sk = randTerm (cfg.baseA + 6) 64
      · apply kemPk_memoProjects_of_sk; rw [ha6]
        exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.2.1))
      · by_cases h26 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
        · apply kemPk_memoProjects_of_sk; rw [h26.2]
          exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0
            (Or.inr (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h26.1).2.1))
        · by_cases hfill : isFillKemPk cfg x.sk
          · exact hFill _ (((fillAllowed_kemPk cfg _ x.sk).mp hf).1 hfill)
          · have hs' : SafeTerm cfg x.sk := by
              rcases (safeTerm_kemPk cfg x.sk).mp hs with h | h | h | h
              · exact absurd h h16
              · exact absurd h ha6
              · exact absurd h h26
              · exact h
            have hd' : termDepth x.sk ≤ cfg.M := by
              change termDepth (DY.PQKem.kemPk x.sk) ≤ cfg.M at hd
              rw [termDepth_kemPk] at hd; omega
            have hf' : FillAllowed cfg (·.AttackerKnows tr_k) x.sk :=
              ((fillAllowed_kemPk cfg _ x.sk).mp hf).2
            apply kemPk_memoProjects_of_sk
            refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) hs' hd' hf'
            change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
              (projTerm cfg (DY.PQKem.kemPk x.sk))).memo
            rw [projTerm_kemPk]; simp only [ha6, h26, hfill, ↓reduceIte]
            rw [gamma'_kemPk_eq]
            simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact hz
  · -- 11. KemEncap
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    have hs' := (safeTerm_kemEncap cfg x).mp hs
    have hd' : termDepth x.pk ≤ cfg.M ∧ termDepth x.entropy ≤ cfg.M := by
      rw [termDepth_kemEncap] at hd; omega
    have hf' := (fillAllowed_kemEncap cfg _ x).mp hf
    have he_gam : gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy) =
        gamma cfg.interp cfg.SN cfg.gN x.entropy :=
      gamma_projTerm cfg hHyps x.entropy hs'.2 hd'.2
    have hSub1 : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pk)).memo,
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
        z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
      intro z hz h32 h64
      apply hSub z _ h32 h64
      rw [projTerm_kemEncap, gamma'_kemEncap_eq]
      split
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hz)
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact Or.inl hz
    have hSub2 : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).memo,
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
        z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
      intro z hz h32 h64
      apply hSub z _ h32 h64
      rw [projTerm_kemEncap, gamma'_kemEncap_eq]
      split
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hz)
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact Or.inr hz
    rw [gamma'_kemEncap_eq] at hy
    split at hy
    · next h32e =>
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · refine ⟨hs, hd, hFillMono _ hf, ?_⟩
        have hgam := gamma_projTerm cfg hHyps x.pack hs hd
        have h32e0 : (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).bytes.length = 32 := by
          change (gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).length = 32
          rw [he_gam]; exact h32e
        have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pack)).bytes =
            (gamma' cfg.interp cfg.SN cfg.gN x.pack).bytes := hgam
        rw [projTerm_kemEncap, gamma'_kemEncap_eq] at hb
        simp only [h32e0, ↓reduceIte, node] at hb
        rw [gamma'_kemEncap_eq] at hb; simp only [h32e, ↓reduceIte, node] at hb
        exact hSub _ (by
          rw [projTerm_kemEncap, gamma'_kemEncap_eq]
          simp only [h32e0, ↓reduceIte, node, List.mem_cons]
          left; rw [hb]) hcol.2.2.1 hcol.2.2.2
      · exact ih1 hSub1 hs'.1 hd'.1 hf'.1 y h1 hcol
      · exact ih2 hSub2 hs'.2 hd'.2 hf'.2 y h2 hcol
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with h1 | h2
      · exact ih1 hSub1 hs'.1 hd'.1 hf'.1 y h1 hcol
      · exact ih2 hSub2 hs'.2 hd'.2 hf'.2 y h2 hcol
  · -- 12. KemSS
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    have hs' := (safeTerm_kemSS cfg x).mp hs
    have hd' : termDepth x.pk ≤ cfg.M ∧ termDepth x.entropy ≤ cfg.M := by
      rw [termDepth_kemSS] at hd; omega
    have hf' := (fillAllowed_kemSS cfg _ x).mp hf
    have he_gam : gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy) =
        gamma cfg.interp cfg.SN cfg.gN x.entropy :=
      gamma_projTerm cfg hHyps x.entropy hs'.2 hd'.2
    have hSub1 : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pk)).memo,
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
        z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
      intro z hz h32 h64
      apply hSub z _ h32 h64
      rw [projTerm_kemSS, gamma'_kemSS_eq]
      split
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hz)
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact Or.inl hz
    have hSub2 : ∀ z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).memo,
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
        z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
      intro z hz h32 h64
      apply hSub z _ h32 h64
      rw [projTerm_kemSS, gamma'_kemSS_eq]
      split
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hz)
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact Or.inr hz
    rw [gamma'_kemSS_eq] at hy
    split at hy
    · next h32e =>
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · refine ⟨hs, hd, hFillMono _ hf, ?_⟩
        have hgam := gamma_projTerm cfg hHyps x.pack hs hd
        have h32e0 : (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).bytes.length = 32 := by
          change (gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.entropy)).length = 32
          rw [he_gam]; exact h32e
        have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.pack)).bytes =
            (gamma' cfg.interp cfg.SN cfg.gN x.pack).bytes := hgam
        rw [projTerm_kemSS, gamma'_kemSS_eq] at hb
        simp only [h32e0, ↓reduceIte, node] at hb
        rw [gamma'_kemSS_eq] at hb; simp only [h32e, ↓reduceIte, node] at hb
        exact hSub _ (by
          rw [projTerm_kemSS, gamma'_kemSS_eq]
          simp only [h32e0, ↓reduceIte, node, List.mem_cons]
          left; rw [hb]) hcol.2.2.1 hcol.2.2.2
      · exact ih1 hSub1 hs'.1 hd'.1 hf'.1 y h1 hcol
      · exact ih2 hSub2 hs'.2 hd'.2 hf'.2 y h2 hcol
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with h1 | h2
      · exact ih1 hSub1 hs'.1 hd'.1 hf'.1 y h1 hcol
      · exact ih2 hSub2 hs'.2 hd'.2 hf'.2 y h2 hcol
  · -- 13. KemRej
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    by_cases hfill : isFillKemRej cfg x.sk
    · exact hFill _ (((fillAllowed_kemRej cfg _ x).mp hf).1 hfill) y hy hcol
    · rw [gamma'_kemRej_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      have hs' := (safeTerm_kemRej cfg x).mp hs
      have hd' : termDepth x.sk ≤ cfg.M ∧ termDepth x.cipher ≤ cfg.M := by
        rw [termDepth_kemRej] at hd; omega
      have hf' := (fillAllowed_kemRej cfg _ x).mp hf
      rcases hy with rfl | h1 | h2
      · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_kemRej] at this; cases this
      · rcases hs'.1 with h16 | hssk
        · rw [h16] at h1
          exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0
            (Or.inr (Or.inr hrl.2.2.2.2.1)) y h1 hcol
        · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hssk hd'.1 hf'.2.1 y h1 hcol
          rw [projTerm_kemRej]; simp only [hfill, ↓reduceIte]
          rw [gamma'_kemRej_eq]
          simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl hz)
      · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2.2 y h2 hcol
        rw [projTerm_kemRej]; simp only [hfill, ↓reduceIte]
        rw [gamma'_kemRej_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hz)
  · -- 14. Vk
    intro x ih hSub hs hd hf
    apply vk_memoProjects_of_sk
    have hs' := (safeTerm_vk cfg x.sk).mp hs
    have hd' : termDepth x.sk ≤ cfg.M := by
      change termDepth (DY.Signature.vk x.sk) ≤ cfg.M at hd
      rw [termDepth_vk] at hd; omega
    have hf' := (fillAllowed_vk cfg _ x.sk).mp hf
    refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) hs' hd' hf'
    change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg (DY.Signature.vk x.sk))).memo
    rw [projTerm_vk, gamma'_vk_eq]
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hz
  · -- 15. Sign
    intro x ih1 ih2 ih3 hSub hs hd hf
    rcases (safeTerm_sign cfg x).mp hs with h1 | h2 | h3 | h4 | h5 | ⟨_, hsk, hnon, hmsg⟩
    · rw [h1]
      exact sign_memoProjects_of_args
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.1)))
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.1)))
        (concat_memoProjects (lit_memoProjects cfg r0 trN tr0 vis0 _)
          (dhPk_memoProjects_of_sk hc
            (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.2.2.2.2.1)))))
    · rw [h2]
      exact sign_memoProjects_of_args
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.1)))
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.2.2.1)))
        (concat_memoProjects (lit_memoProjects cfg r0 trN tr0 vis0 _)
          (kemPk_memoProjects_of_sk
            (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.2.1)))))
    · rw [h3.2]
      exact sign_memoProjects_of_args
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1)))
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0
          (Or.inr (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h3.1).2.2)))
        (concat_memoProjects (lit_memoProjects cfg r0 trN tr0 vis0 _)
          (kemPk_memoProjects_of_sk
            (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0
              (Or.inr (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h3.1).2.1)))))
    · rw [h4]
      exact sign_memoProjects_of_args
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1)))
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.1)))
        (concat_memoProjects (lit_memoProjects cfg r0 trN tr0 vis0 _)
          (dhPk_memoProjects_of_sk hc
            (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.1)))))
    · rw [h5]
      exact sign_memoProjects_of_args
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1)))
        (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.1)))
        (concat_memoProjects (lit_memoProjects cfg r0 trN tr0 vis0 _)
          (kemPk_memoProjects_of_sk
            (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.1)))))
    · by_cases hfill : isFillSign cfg x.nonce
      · exact hFill _ (((fillAllowed_sign cfg _ x).mp hf).1 hfill)
      · have hne1 : x.pack ≠ cfg.extraSigSpkA := fun heq => by
          have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq)
          rw [this, safeTerm_randTerm] at hnon; exact hnon.2.2.2.2.1 rfl
        have hne2 : x.pack ≠ cfg.extraSigPqA := fun heq => by
          have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq)
          rw [this, safeTerm_randTerm] at hnon; exact hnon.2.2.2.2.2.2.1 rfl
        have hne3 : ¬ (cfg.w.withOpk = true ∧ x.pack = ProjCfg.extraSigOtB) := by
          rintro ⟨hw, heq⟩
          have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq)
          rw [this, safeTerm_randTerm] at hnon; exact (hnon.2.2.2.2.2.2.2 hw).2 rfl
        have hd' : termDepth x.sk ≤ cfg.M ∧ termDepth x.nonce ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by
          rw [termDepth_sign] at hd; omega
        have hf' := ((fillAllowed_sign cfg _ x).mp hf).2
        have hproj : projTerm cfg x.pack =
            DY.Signature.sign (projTerm cfg x.sk) (projTerm cfg x.nonce) (projTerm cfg x.msg) := by
          rw [projTerm_sign]; simp only [hne1, hne2, hne3, hfill, ↓reduceIte]
        have hSub_all : ∀ z,
            (z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.sk)).memo ∨
             z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.nonce)).memo ∨
             z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.msg)).memo) →
            z.2.2.length ≠ 32 → z.2.2.length ≠ 64 →
            z ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
              (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
          intro z hz h32 h64
          apply hSub z _ h32 h64
          rw [hproj]
          change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
            ({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce, msg := projTerm cfg x.msg } :
              DY.Signature.Sign.SubF DY.Bytes).pack).memo
          rw [gamma'_sign_eq]
          simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append]
          rcases hz with hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr hz)
        exact sign_memoProjects_of_args
          (ih1 (fun z hz => hSub_all z (Or.inl hz)) hsk hd'.1 hf'.1)
          (ih2 (fun z hz => hSub_all z (Or.inr (Or.inl hz))) hnon hd'.2.1 hf'.2.1)
          (ih3 (fun z hz => hSub_all z (Or.inr (Or.inr hz))) hmsg hd'.2.2 hf'.2.2)
  · -- 16. SpqrInit
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrInit_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    have hs' := (safeTerm_spqrInit cfg x).mp hs
    have hd' : termDepth x.authKey ≤ cfg.M ∧ termDepth x.params ≤ cfg.M := by
      rw [termDepth_spqrInit] at hd; omega
    have hf' := (fillAllowed_spqrInit cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrInit, gamma'_spqrInit_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrInit, gamma'_spqrInit_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inr hz
  · -- 17. SpqrSendSt
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrSendSt_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    have hs' := (safeTerm_spqrSendSt cfg x).mp hs
    have hd' : termDepth x.st ≤ cfg.M ∧ termDepth x.coins ≤ cfg.M := by
      rw [termDepth_spqrSendSt] at hd; omega
    have hf' := (fillAllowed_spqrSendSt cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrSendSt, gamma'_spqrSendSt_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrSendSt, gamma'_spqrSendSt_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inr hz
  · -- 18. SpqrSendKey
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrSendKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    have hs' := (safeTerm_spqrSendKey cfg x).mp hs
    have hd' : termDepth x.st ≤ cfg.M ∧ termDepth x.coins ≤ cfg.M := by
      rw [termDepth_spqrSendKey] at hd; omega
    have hf' := (fillAllowed_spqrSendKey cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrSendKey, gamma'_spqrSendKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrSendKey, gamma'_spqrSendKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inr hz
  · -- 19. SpqrSendMsg
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrSendMsg_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    have hs' := (safeTerm_spqrSendMsg cfg x).mp hs
    have hd' : termDepth x.st ≤ cfg.M ∧ termDepth x.coins ≤ cfg.M := by
      rw [termDepth_spqrSendMsg] at hd; omega
    have hf' := (fillAllowed_spqrSendMsg cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrSendMsg, gamma'_spqrSendMsg_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrSendMsg, gamma'_spqrSendMsg_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inr hz
  · -- 20. SpqrRecvSt
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrRecvSt_eq] at hy
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    have hs' := (safeTerm_spqrRecvSt cfg x).mp hs
    have hd' : termDepth x.st ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by
      rw [termDepth_spqrRecvSt] at hd; omega
    have hf' := (fillAllowed_spqrRecvSt cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrRecvSt, gamma'_spqrRecvSt_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrRecvSt, gamma'_spqrRecvSt_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inr hz
  · -- 21. SpqrRecvKey
    intro x ih1 ih2 hSub hs hd hf y hy hcol
    rw [gamma'_spqrRecvKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    have hs' := (safeTerm_spqrRecvKey cfg x).mp hs
    have hd' : termDepth x.st ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by
      rw [termDepth_spqrRecvKey] at hd; omega
    have hf' := (fillAllowed_spqrRecvKey cfg _ x).mp hf
    rcases hy with h1 | h2
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrRecvKey, gamma'_spqrRecvKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2 hd'.2 hf'.2 y h2 hcol
      rw [projTerm_spqrRecvKey, gamma'_spqrRecvKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inr hz
  · -- 22. SpqrChainKey
    intro x ih1 ih2 ih3 hSub hs hd hf y hy hcol
    rw [gamma'_spqrChainKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    have hs' := (safeTerm_spqrChainKey cfg x).mp hs
    have hd' : termDepth x.authKey ≤ cfg.M ∧ termDepth x.params ≤ cfg.M ∧ termDepth x.idx ≤ cfg.M := by
      rw [termDepth_spqrChainKey] at hd; omega
    have hf' := (fillAllowed_spqrChainKey cfg _ x).mp hf
    rcases hy with h1 | h2 | h3
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_spqrChainKey, gamma'_spqrChainKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inl hz
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hcol
      rw [projTerm_spqrChainKey, gamma'_spqrChainKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inr (Or.inl hz)
    · refine ih3 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hcol
      rw [projTerm_spqrChainKey, gamma'_spqrChainKey_eq]
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inr (Or.inr hz)
  · -- 23. TrWire
    intro x ih1 ih2 ih3 hSub hs hd hf y hy hcol
    rw [gamma'_trWire_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    have hs' := (safeTerm_trWire cfg x).mp hs
    have hd' : termDepth x.senderRatchetKey ≤ cfg.M ∧ termDepth x.ciphertext ≤ cfg.M ∧
        termDepth x.pqRatchet ≤ cfg.M := by
      rw [termDepth_trWire] at hd; omega
    have hf' := (fillAllowed_trWire cfg _ x).mp hf
    rcases hy with rfl | h1 | h2 | h3
    · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_trWire] at this; cases this
    · refine ih1 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.1 hd'.1 hf'.1 y h1 hcol
      rw [projTerm_trWire, gamma'_trWire_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hz)
    · refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hcol
      rw [projTerm_trWire, gamma'_trWire_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inl hz))
    · refine ih3 (fun z hz h32 h64 => hSub z ?_ h32 h64) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hcol
      rw [projTerm_trWire, gamma'_trWire_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr hz))

/-- Attacker-knowledge closure of `MemoProjectsToPrefix` on any prefix `tr_k ≤ trN`: every Dolev-Yao
deduction output is `AttackerKnows tr_k ⊆ trN`, so any unknown `assumedInjectiveKg` subterm must
originate inside a `BaseAttackerKnows tr_k` message. -/
private theorem memoProjects_attackerKnows {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp)
    (hle : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MemoProjectsToPrefix cfg r0 trN tr0 vis0 b)
    {b : DY.Bytes} (hk : b.AttackerKnows tr_k) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 b := by
  have hInv : ∀ u, u.AttackerKnows tr_k →
      u.AttackerKnows tr_k ∧ MemoProjectsToPrefix cfg r0 trN tr0 vis0 u := by
    intro u hku
    refine composed_attackerKnows_ind
      (P := fun v => v.AttackerKnows tr_k ∧ MemoProjectsToPrefix cfg r0 trN tr0 vis0 v)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hku
    · intro x hx; exact ⟨DY.Bytes.AttackerKnows.prove_from_base x tr_k hx, hBase x hx⟩
    · intro bs
      exact ⟨DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr_k
        (by rw [DY.Literal.literalToBytes.attackerKnowledge_pred]; exact ⟨bs, rfl⟩),
        lit_memoProjects cfg r0 trN tr0 vis0 ⟨bs⟩⟩
    · intro l r ⟨hkl, h1⟩ ⟨hkr, h2⟩
      exact ⟨DY.Concat.attacker_knows_concat l r tr_k hkl hkr, concat_memoProjects h1 h2⟩
    · intro l r ⟨hkc, h⟩
      refine ⟨?_, fun y hy hcol => h y ?_ hcol⟩
      · have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hkc
        rw [DY.Concat.split_concat] at hsp; exact hsp.1
      · rw [gamma'_concat_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hy)
    · intro l r ⟨hkc, h⟩
      refine ⟨?_, fun y hy hcol => h y ?_ hcol⟩
      · have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hkc
        rw [DY.Concat.split_concat] at hsp; exact hsp.2
      · rw [gamma'_concat_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hy)
    · intro sk ⟨hksk, h⟩
      exact ⟨DY.DiffieHellman.attacker_knows_dhPk sk tr_k hksk, dhPk_memoProjects_of_sk hc h⟩
    · intro pk sk ⟨hkpk, h1⟩ ⟨hksk, h2⟩
      have hkn := DY.DiffieHellman.attacker_knows_dh pk sk tr_k hkpk hksk
      refine ⟨hkn, fun y hy hcol => ?_⟩
      cases hvp : pk.view? DY.DiffieHellman.DhPk.SubF with
      | none =>
        simp only [DY.DiffieHellman.dh, hvp] at hy
        rw [gamma'_dh_pack_eq] at hy
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
        · exact h1 y ha hcol
        · exact h2 y hb hcol
      | some sp =>
        have hpk_eq := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
        rw [hvp] at hpk_eq
        by_cases hle' : sk ≤ sp.sk
        · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte] at hy
          rw [gamma'_dh_pack_eq] at hy
          simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | ha | hb
          · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
          · dsimp only at hpk_eq
            exact h1 y (by rw [← hpk_eq]; exact ha) hcol
          · exact h2 y hb hcol
        · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte] at hy
          rw [gamma'_dh_pack_eq] at hy
          simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | ha | hb
          · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
          · exact dhPk_memoProjects_of_sk hc h2 y ha hcol
          · refine h1 y ?_ hcol
            rw [← hpk_eq]
            change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.DiffieHellman.dhPk sp.sk)).memo
            rw [gamma'_dhPk_eq]
            simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
            exact Or.inr hb
    · intro s i ⟨hks, h1⟩ ⟨hki, h2⟩
      refine ⟨DY.KdfExtract.attacker_knows_kdfExtract s i tr_k hks hki, fun y hy hcol => ?_⟩
      rw [gamma'_kdf_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | ha | hb
      · exact absurd (length_hmacWith_32 _ _ _) hcol.2.2.1
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkm, h3⟩
      have hkn := DY.SymEnc.attacker_knows_symEnc k iv m tr_k hkk hkiv hkm
      refine ⟨hkn, fun y hy hcol => ?_⟩
      rw [gamma'_sym_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | ha | hb | hc'
      · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hcol.2.1
      · exact h1 y ha hcol
      · exact h2 y hb hcol
      · exact h3 y hc' hcol
    · intro k iv m ⟨hkk, _⟩ ⟨hkiv, _⟩ ⟨hkct, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symDec k iv _ m tr_k hkk hkiv hkct (DY.SymEnc.symDec_symEnc _ _ _),
        fun y hy hcol => h3 y ?_ hcol⟩
      rw [gamma'_sym_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr hy))
    · intro m ⟨hkm, h1⟩
      have hkn := DY.Trunc.attacker_knows_trunc8 m tr_k hkm
      refine ⟨hkn, fun y hy hcol => ?_⟩
      rw [gamma'_trunc_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
      rcases hy with rfl | ha
      · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hcol.2.1
      · exact h1 y ha hcol
    · intro k v t ⟨hkk, h1⟩
      have hkn : (DY.X25519.x25519TorsionVariant k v t).AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr_k ⟨k, v, t, rfl, hkk⟩
      have hnorm : MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.X25519.normalizeX25519Key k) := by
        unfold DY.X25519.normalizeX25519Key
        cases hv : k.view? DY.X25519.Variant.SubF with
        | none => exact h1
        | some x =>
          have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF k
          rw [hv] at hp
          intro y hy hcol
          refine h1 y ?_ hcol
          rw [← hp, gamma'_var_eq]
          simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
          exact Or.inr hy
      refine ⟨hkn, ?_⟩
      unfold DY.X25519.x25519TorsionVariant
      split
      · exact hnorm
      · intro y hy hcol
        rw [gamma'_var_eq] at hy
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
        rcases hy with rfl | ha
        · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_var] at this; cases this
        · exact hnorm y ha hcol
    · intro x ⟨hkx, h1⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ tr_k
        ⟨x, hkx, rfl⟩, fun y hy hcol => h1 y ?_ hcol⟩
      rw [gamma'_var_eq]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
      exact Or.inr hy
    · intro sk ⟨hksk, h1⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ tr_k ⟨sk, rfl, hksk⟩,
        kemPk_memoProjects_of_sk h1⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).1.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ tr_k
          ⟨pk, e, (DY.PQKem.kemEncap pk e).2, rfl, hkpk, hke⟩
      refine ⟨hkn, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_kemEncap_eq] at hy
      split at hy
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hcol.2.1
        · exact h1 y ha hcol
        · exact h2 y hb hcol
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        rcases hy with ha | hb
        · exact h1 y ha hcol
        · exact h2 y hb hcol
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).2.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr_k
          ⟨pk, e, (DY.PQKem.kemEncap pk e).1, rfl, hkpk, hke⟩
      refine ⟨hkn, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_kemSS_eq] at hy
      split at hy
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hcol.2.1
        · exact h1 y ha hcol
        · exact h2 y hb hcol
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        rcases hy with ha | hb
        · exact h1 y ha hcol
        · exact h2 y hb hcol
    · intro sk e ⟨hksk, _⟩ ⟨hkc, h2⟩
      have hkn : (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ tr_k
          ⟨sk, (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1,
            (kemDecap_eq_some_iff.mpr ⟨e, rfl, rfl⟩).symm, hksk, hkc⟩
      refine ⟨hkn, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
      have hchild : ∀ z, (z ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).memo ∨
          z ∈ (gamma' cfg.interp cfg.SN cfg.gN e).memo) →
          z ∈ (gamma' cfg.interp cfg.SN cfg.gN
            ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo := by
        intro z hz; rw [gamma'_kemEncap_eq]
        split
        · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons, List.mem_append]; exact Or.inr hz
        · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append]; exact hz
      rw [gamma'_kemSS_eq] at hy
      split at hy
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hcol.2.1
        · exact h2 y (hchild y (Or.inl ha)) hcol
        · exact h2 y (hchild y (Or.inr hb)) hcol
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        exact h2 y (hchild y hy) hcol
    · intro sk ct ⟨hksk, h1⟩ ⟨hkct, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ tr_k
        ⟨sk, ct, rfl, hksk, hkct⟩, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_kemRej_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | ha | hb
      · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_kemRej] at this; cases this
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro sk ⟨hksk, h1⟩
      exact ⟨DY.Signature.attacker_knows_vk sk tr_k hksk, vk_memoProjects_of_sk h1⟩
    · intro sk nonce msg ⟨hksk, h1⟩ ⟨hknon, h2⟩ ⟨hkmsg, h3⟩
      exact ⟨DY.Signature.attacker_knows_sign sk nonce msg tr_k hksk hknon hkmsg,
        sign_memoProjects_of_args h1 h2 h3⟩
    · intro a p ⟨hka, h1⟩ ⟨hkp, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ tr_k ⟨a, p, rfl, hka, hkp⟩,
        fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_spqrInit_eq] at hy
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with ha | hb
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro a p idx ⟨hka, h1⟩ ⟨hkp, h2⟩ ⟨hki, h3⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ tr_k
        ⟨a, p, idx, rfl, hka, hkp, hki⟩, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ authKey := a, params := p, idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_spqrChainKey_eq] at hy
      simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with ha | hb | hc'
      · exact h1 y ha hcol
      · exact h2 y hb hcol
      · exact h3 y hc' hcol
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ tr_k
        ⟨st, c, rfl, hkst, hkc⟩, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_spqrSendSt_eq] at hy
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with ha | hb
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ tr_k
        ⟨st, c, rfl, hkst, hkc⟩, fun y hy hcol => ?_⟩
      dsimp only [DY.Spqr.spqrSend] at hy
      cases hv : st.view? DY.Spqr.InitState.SubF with
      | none =>
        rw [hv] at hy
        rw [gamma'_spqrSendKey_eq] at hy
        simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        rcases hy with ha | hb
        · exact h1 y ha hcol
        · exact h2 y hb hcol
      | some x =>
        rw [hv] at hy
        have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
        rw [hv] at hp
        unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm at hy
        rw [gamma'_spqrChainKey_eq] at hy
        simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        rcases hy with ha | hb | hc'
        · refine h1 y ?_ hcol; rw [← hp, gamma'_spqrInit_eq]
          simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
          exact Or.inl ha
        · refine h1 y ?_ hcol; rw [← hp, gamma'_spqrInit_eq]
          simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
          exact Or.inr hb
        · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ hc' hcol.1)
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ tr_k
        ⟨st, c, rfl, hkst, hkc⟩, fun y hy hcol => ?_⟩
      change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
        ({ st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_spqrSendMsg_eq] at hy
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with ha | hb
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro st m idx r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hkn : r.1.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ tr_k
          ⟨st, m, idx, r, hrecv, rfl, hkst, hkm⟩
      have hr1 : r.1 = ({ st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
        unfold DY.Spqr.spqrRecv at hrecv
        split at hrecv; cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none => rw [hv] at hrecv; injection hrecv with h'; rw [← h']
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ => rw [hd] at hrecv; injection hrecv with h'; rw [← h']
      refine ⟨hkn, fun y hy hcol => ?_⟩
      rw [hr1, gamma'_spqrRecvSt_eq] at hy
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with ha | hb
      · exact h1 y ha hcol
      · exact h2 y hb hcol
    · intro st m idx r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hkn : r.2.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ tr_k
          ⟨st, m, idx, r, hrecv, rfl, hkst, hkm⟩
      refine ⟨hkn, fun y hy hcol => ?_⟩
      unfold DY.Spqr.spqrRecv at hrecv
      split at hrecv; cases hrecv
      cases hv : st.view? DY.Spqr.InitState.SubF with
      | none =>
        rw [hv] at hrecv; injection hrecv with h'; rw [← h'] at hy
        rw [gamma'_spqrRecvKey_eq] at hy
        simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hy
        rcases hy with ha | hb
        · exact h1 y ha hcol
        · exact h2 y hb hcol
      | some x =>
        have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
        rw [hv] at hp hrecv; dsimp only at hrecv
        cases hd : DY.Spqr.spqrParamsDir? x.params with
        | none => rw [hd] at hrecv; cases hrecv
        | some _ =>
          rw [hd] at hrecv; injection hrecv with h'; rw [← h'] at hy
          dsimp only at hy
          split at hy
          · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ hy hcol.1)
          · unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrDirectionParams
              DY.Spqr.encodeSpqrIndexTerm at hy
            rw [gamma'_spqrChainKey_eq] at hy
            simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.mem_append] at hy
            rcases hy with ha | hb | hc'
            · refine h1 y ?_ hcol; rw [← hp, gamma'_spqrInit_eq]
              simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_append]
              exact Or.inl ha
            · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ hb hcol.1)
            · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ hc' hcol.1)
    · intro x ⟨hkx, h1⟩
      refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inl ⟨x, hkx, Or.inl rfl⟩), fun y hy hcol => h1 y ?_ hcol⟩,
        ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inl ⟨x, hkx, Or.inr rfl⟩), fun y hy hcol => h1 y ?_ hcol⟩⟩
      · rw [gamma'_spqrInit_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inl hy
      · rw [gamma'_spqrInit_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inr hy
    · intro x ⟨hkx, h1⟩
      refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inr (Or.inl ⟨x, hkx, Or.inl rfl⟩)), fun y hy hcol => h1 y ?_ hcol⟩,
        ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inr (Or.inl ⟨x, hkx, Or.inr rfl⟩)), fun y hy hcol => h1 y ?_ hcol⟩⟩
      · rw [gamma'_spqrSendSt_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inl hy
      · rw [gamma'_spqrSendSt_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inr hy
    · intro x ⟨hkx, h1⟩
      refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inr (Or.inr ⟨x, hkx, Or.inl rfl⟩)), fun y hy hcol => h1 y ?_ hcol⟩,
        ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k
          (Or.inr (Or.inr ⟨x, hkx, Or.inr rfl⟩)), fun y hy hcol => h1 y ?_ hcol⟩⟩
      · rw [gamma'_spqrRecvSt_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inl hy
      · rw [gamma'_spqrRecvSt_eq]
        simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
        exact Or.inr hy
    · intro x ⟨hk1, h1⟩ ⟨hk2, h2⟩ ⟨hk3, h3⟩
      refine ⟨DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ tr_k hk1 hk2 hk3, fun y hy hcol => ?_⟩
      rw [gamma'_trWire_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | ha | hb | hc'
      · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_trWire] at this; cases this
      · exact h1 y ha hcol
      · exact h2 y hb hcol
      · exact h3 y hc' hcol
    · intro x ⟨hkx, h1⟩
      have ⟨hk1, hk2, hk3⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr_k hkx
      refine ⟨⟨hk1, fun y hy hcol => h1 y ?_ hcol⟩,
        ⟨hk2, fun y hy hcol => h1 y ?_ hcol⟩,
        ⟨hk3, fun y hy hcol => h1 y ?_ hcol⟩⟩
      · rw [gamma'_trWire_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hy)
      · rw [gamma'_trWire_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inl hy))
      · rw [gamma'_trWire_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inr hy))
  exact (hInv b hk).2

/-! ## 4. `BaseAndSkippedInv` Along `MatchesEventsAtKeygen` and `.send` Memo Projection -/

/-! ### 4a. Key-Schedule `MemoProjectsToPrefix` Closure Lemmas -/

private theorem kdfExtract_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {s i : DY.Bytes}
    (hs : MemoProjectsToPrefix cfg r0 trN tr0 vis0 s)
    (hi : MemoProjectsToPrefix cfg r0 trN tr0 vis0 i) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.KdfExtract.kdfExtract s i) := by
  intro y hy hcol
  rw [gamma'_kdf_eq] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact absurd (length_hmacWith_32 _ _ _) hcol.2.2.1
  · exact hs y h1 hcol
  · exact hi y h2 hcol

private theorem hmac_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {k m : DY.Bytes}
    (hk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 k)
    (hm : MemoProjectsToPrefix cfg r0 trN tr0 vis0 m) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (hmac k m) :=
  kdfExtract_memoProjects hk hm

private theorem literalToBytes_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} (b : ByteArray) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Literal.literalToBytes b) :=
  lit_memoProjects cfg r0 trN tr0 vis0 { lit := b }

private theorem hkdfBlock1_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {prk info : DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 prk)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 info) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (hkdfBlock1 prk info) :=
  hmac_memoProjects h1 (concat_memoProjects h2 (literalToBytes_memoProjects _))

private theorem hkdfBlock2_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {prk info : DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 prk)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 info) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (hkdfBlock2 prk info) :=
  hmac_memoProjects h1
    (concat_memoProjects (hkdfBlock1_memoProjects h1 h2)
      (concat_memoProjects h2 (literalToBytes_memoProjects _)))

private theorem hkdfBlock3_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {prk info : DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 prk)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 info) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (hkdfBlock3 prk info) :=
  hmac_memoProjects h1
    (concat_memoProjects (hkdfBlock2_memoProjects h1 h2)
      (concat_memoProjects h2 (literalToBytes_memoProjects _)))

private theorem kdfRk_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {rk dhOut : DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 rk)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 dhOut) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (kdfRk rk dhOut).1 ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (kdfRk rk dhOut).2 :=
  ⟨hkdfBlock1_memoProjects (hmac_memoProjects h1 h2) (literalToBytes_memoProjects _),
   hkdfBlock2_memoProjects (hmac_memoProjects h1 h2) (literalToBytes_memoProjects _)⟩

private theorem normalizeX25519Key_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {pk : DY.Bytes}
    (h : MemoProjectsToPrefix cfg r0 trN tr0 vis0 pk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.X25519.normalizeX25519Key pk) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : pk.view? DY.X25519.Variant.SubF with
  | none => exact h
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
    rw [hv] at hp
    intro y hy hcol
    apply h y _ hcol
    rw [← hp, gamma'_var_eq]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
    exact Or.inr hy

private theorem dh_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) {a b : DY.Bytes}
    (ha : MemoProjectsToPrefix cfg r0 trN tr0 vis0 a)
    (hb : MemoProjectsToPrefix cfg r0 trN tr0 vis0 b) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.DiffieHellman.dh a b) := by
  intro y hy hcol
  simp only [DY.DiffieHellman.dh] at hy
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [hv] at hy; dsimp only at hy
    rw [gamma'_dh_pack_eq] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
    · exact ha y h1 hcol
    · exact hb y h2 hcol
  | some x =>
    have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
    rw [hv] at hp hy; dsimp only at hy
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte] at hy
      rw [gamma'_dh_pack_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
      · cases x with | mk xsk =>
        dsimp only at hp h1
        have h1' : y ∈ (gamma' cfg.interp cfg.SN cfg.gN
            (DY.BytesView.pack ({ sk := xsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes))).memo := h1
        rw [hp] at h1'; exact ha y h1' hcol
      · exact hb y h2 hcol
    · simp only [hle, ↓reduceIte] at hy
      rw [gamma'_dh_pack_eq] at hy
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · exact absurd (hc.1.x25519_agreement_length _ _) hcol.2.2.1
      · change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.DiffieHellman.dhPk b)).memo at h1
        exact dhPk_memoProjects_of_sk hc hb y h1 hcol
      · apply ha y _ hcol
        rw [← hp]
        change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.DiffieHellman.dhPk x.sk)).memo
        rw [gamma'_dhPk_eq]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]
        exact Or.inr h2

private theorem agree_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) {pk sk : DY.Bytes}
    (hpk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 pk)
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (agree pk sk) :=
  dh_memoProjects hc (normalizeX25519Key_memoProjects hpk) hsk

private theorem createChain_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) {rk theirPk ourSk : DY.Bytes}
    (hrk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 rk)
    (hpk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 theirPk)
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ourSk) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (createChain rk theirPk ourSk).1 ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (createChain rk theirPk ourSk).2 :=
  kdfRk_memoProjects hrk (agree_memoProjects hc hpk hsk)

private theorem kdfCk_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {ck : DY.Bytes}
    (hck : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ck) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (kdfCk ck).1 ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (kdfCk ck).2 :=
  ⟨hmac_memoProjects hck (literalToBytes_memoProjects _),
   hmac_memoProjects hck (literalToBytes_memoProjects _)⟩

private theorem chainKeyAt_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {ck : DY.Bytes}
    (hck : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ck) (n : Nat) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (chainKeyAt ck n) := by
  induction n generalizing ck with
  | zero => exact hck
  | succ k ih => exact ih (kdfCk_memoProjects hck).1

private theorem kemRejKey_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {sk ct : DY.Bytes}
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk)
    (hct : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ct) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.PQKem.kemRejKey sk ct) := by
  intro y hy hcol
  change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
    ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_kemRej_eq] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · have := hcol.1; dsimp only at this; rw [assumedInjectiveKg_kemRej] at this; cases this
  · exact hsk y h1 hcol
  · exact hct y h2 hcol

private theorem realKemPk_length (seed : HwBytes) :
    (DY.Libsignal.Composed.Refinement.Keygen.realKemPk seed).length = 1568 := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.realKemPk CryptoGames.MLKEM.kyber1024KeyPair
    CryptoGames.MLKEM.kyber1024KeyPairWith
  exact List.Vector.toList_length _

private theorem kemDecap_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hreal : RealPrimsMatchKg cfg.interp) {sk ct ss : DY.Bytes}
    (hsk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 sk)
    (hct : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ct)
    (hdec : errToOption (DY.PQKem.kemDecap sk ct) = some ss) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 ss := by
  obtain ⟨e, hct_eq, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  intro y hy hcol
  change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
    ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_kemSS_eq] at hy
  have hct_e : ∀ z ∈ (gamma' cfg.interp cfg.SN cfg.gN e).memo,
      z ∈ (gamma' cfg.interp cfg.SN cfg.gN ct).memo := by
    intro z hz
    rw [hct_eq]
    change z ∈ (gamma' cfg.interp cfg.SN cfg.gN
      ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo
    rw [gamma'_kemEncap_eq]
    split
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hz)
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      exact Or.inr hz
  split at hy
  · next h32 =>
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · have hpk_len : (gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).bytes.length = 1568 := by
        rw [gamma'_kemPk_eq]
        exact realKemPk_length _
      have henc := hreal.2.2.2.2.2.1
        ⟨(gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).bytes, hpk_len⟩
        ⟨(gamma' cfg.interp cfg.SN cfg.gN e).bytes, h32⟩
      simp only [List.Vector.toList] at henc
      have h32' : (((cfg.interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [(gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).bytes,
           (gamma' cfg.interp cfg.SN cfg.gN e).bytes]).getD []).drop 1568).length = 32 := by
        rw [henc]
        simp only [Option.getD_some, List.length_drop, List.length_append]
        have hlen1 := (DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg.Q.encaps
          ⟨(gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).bytes, hpk_len⟩
          ⟨(gamma' cfg.interp cfg.SN cfg.gN e).bytes, h32⟩).1.property
        have hlen2 := (DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg.Q.encaps
          ⟨(gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk sk)).bytes, hpk_len⟩
          ⟨(gamma' cfg.interp cfg.SN cfg.gN e).bytes, h32⟩).2.property
        omega
      exact absurd h32' hcol.2.2.1
    · exact kemPk_memoProjects_of_sk hsk y h1 hcol
    · exact hct y (hct_e y h2) hcol
  · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact kemPk_memoProjects_of_sk hsk y h1 hcol
    · exact hct y (hct_e y h2) hcol

private theorem pqxdhIkm_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 dh1)
    (h2 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 dh2)
    (h3 : MemoProjectsToPrefix cfg r0 trN tr0 vis0 dh3)
    (h4 : ∀ d, dh4 = some d → MemoProjectsToPrefix cfg r0 trN tr0 vis0 d)
    (hss : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ss) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm
  refine concat_memoProjects (literalToBytes_memoProjects _)
    (concat_memoProjects h1 (concat_memoProjects h2 (concat_memoProjects h3 ?_)))
  cases dh4 with
  | none => exact hss
  | some d => exact concat_memoProjects (h4 d rfl) hss

private theorem pqxdhKdf_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {ikm : DY.Bytes}
    (hikm : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ikm) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (pqxdhKdf ikm).rk ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (pqxdhKdf ikm).ck ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (pqxdhKdf ikm).pqr := by
  have hprk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 (hmac DY.Libsignal.TripleRatchet.zeroSalt ikm) :=
    hmac_memoProjects (literalToBytes_memoProjects _) hikm
  exact ⟨hkdfBlock1_memoProjects hprk (literalToBytes_memoProjects _),
         hkdfBlock2_memoProjects hprk (literalToBytes_memoProjects _),
         hkdfBlock3_memoProjects hprk (literalToBytes_memoProjects _)⟩

private theorem spqrInit_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {a p : DY.Bytes}
    (ha : MemoProjectsToPrefix cfg r0 trN tr0 vis0 a)
    (hp : MemoProjectsToPrefix cfg r0 trN tr0 vis0 p) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Spqr.spqrInit a p) := by
  intro y hy hcol
  change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
    ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_spqrInit_eq] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hy
  rcases hy with h1 | h2
  · exact ha y h1 hcol
  · exact hp y h2 hcol

private theorem spqrRecv_key_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hrecv : DY.Spqr.spqrRecv st msg idx = some r)
    (hst : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st)
    (hmsg : MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 r.2 := by
  intro y hy hcol
  unfold DY.Spqr.spqrRecv at hrecv
  split at hrecv; cases hrecv
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at hrecv; injection hrecv with hr'; rw [← hr'] at hy
    rw [gamma'_spqrRecvKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact hst y h1 hcol
    · exact hmsg y h2 hcol
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp hrecv; dsimp only at hrecv
    cases hd : DY.Spqr.spqrParamsDir? x.params with
    | none => rw [hd] at hrecv; cases hrecv
    | some _ =>
      rw [hd] at hrecv; injection hrecv with hr'; rw [← hr'] at hy; dsimp only at hy
      split at hy
      · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ hy hcol.1)
      · unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrDirectionParams
          DY.Spqr.encodeSpqrIndexTerm at hy
        rw [gamma'_spqrChainKey_eq] at hy
        simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append] at hy
        rcases hy with h1 | h2 | h3
        · apply hst y _ hcol
          rw [← hp, gamma'_spqrInit_eq]
          simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append]
          exact Or.inl h1
        · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ h2 hcol.1)
        · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ h3 hcol.1)

private theorem spqrSend_key_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    {st coins : DY.Bytes}
    (hst : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st)
    (hcoins : MemoProjectsToPrefix cfg r0 trN tr0 vis0 coins) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Spqr.spqrSend st coins).2.1 := by
  intro y hy hcol
  unfold DY.Spqr.spqrSend at hy; dsimp only at hy
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at hy
    rw [gamma'_spqrSendKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2
    · exact hst y h1 hcol
    · exact hcoins y h2 hcol
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp hy; dsimp only at hy
    unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm at hy
    rw [gamma'_spqrChainKey_eq] at hy
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hy
    rcases hy with h1 | h2 | h3
    · apply hst y _ hcol
      rw [← hp, gamma'_spqrInit_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl h1
    · apply hst y _ hcol
      rw [← hp, gamma'_spqrInit_eq]
      simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inr h2
    · exact False.elim (literalToBytes_memo_not_inj _ _ _ _ h3 hcol.1)

/-! ### 4b. Stored `TRState` Fields and `BaseAndSkippedInv` -/

private theorem at?_of_ge_sr {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat}
    (hge : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  have hnot : ¬ i < tr.length := Nat.not_lt.mpr hge
  simp [DY.Trace.at?, hnot]

private theorem at?_of_le_sr {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} (hi : i < tr₁.length) :
    (tr₂.at? i : Option E) = (tr₁.at? i : Option E) := by
  have hi2 : i < tr₂.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ hle)
  simp only [DY.Trace.at?, hi, hi2, ↓reduceDIte]
  rw [DY.Trace.at_le tr₁ tr₂ i hi hle]

private theorem at?_append_none_sr {E E' : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has E']
    (hnone : ∀ e : E', (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = none)
    {tr : ExecTrace} {e : E'} {i : Nat} (h : (tr.at? i : Option E) = none) :
    ((tr.append e).at? i : Option E) = none := by
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr e hlt]; exact h
  · by_cases heq : i = tr.length
    · exact at?_append_eq_of_proj tr e heq none (hnone e)
    · exact at?_of_ge_sr (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)

private theorem setupTr4_no_trState (a b : Participant) (i : Nat) :
    (setupTr4 a b).getLocalStateAt TRState i = none := by
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((setupTr4 a b).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) = none by rw [h]; rfl
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  repeat (apply at?_append_none_sr (fun _ => rfl))
  exact at?_of_ge_sr (by simp [DY.Trace.length_eq_1])

private theorem setupTrace_no_trState (r0 : ProtocolSetup)
    (hNe : r0.alice ≠ r0.bob) (i : Nat) :
    (setupTrace r0).getLocalStateAt TRState i = none := by
  rw [SetupBridge.setupTrace_eq_explicit r0 hNe]
  cases hw : r0.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact setupTr4_no_trState r0.alice r0.bob i
  · simp only [↓reduceIte]
    unfold DY.ExecTrace.getLocalStateAt
    suffices h : ((setupTr5 r0.alice r0.bob).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none by rw [h]; rfl
    unfold setupTr5
    apply at?_append_none_sr (fun _ => rfl)
    apply at?_append_none_sr (fun _ => rfl)
    apply at?_append_none_sr (fun _ => rfl)
    apply at?_append_none_sr (fun _ => rfl)
    have h4 := setupTr4_no_trState r0.alice r0.bob i
    unfold DY.ExecTrace.getLocalStateAt at h4
    cases hat : ((setupTr4 r0.alice r0.bob).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) with
    | none => rfl
    | some e => rw [hat] at h4; cases h4

private theorem getLocalStateAt_le {S : Type}
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {i : Nat} {ls : DY.PersistentLocalState.LocalState S}
    (h : tr₁.getLocalStateAt S i = some ls) :
    tr₂.getLocalStateAt S i = some ls := by
  unfold DY.ExecTrace.getLocalStateAt at h ⊢
  cases hat : (tr₁.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h
    have hi : i < tr₁.length := by
      by_contra hge
      rw [at?_of_ge_sr (Nat.le_of_not_lt hge)] at hat; cases hat
    rw [at?_of_le_sr hle hi, hat]; exact h

private theorem getLocalStateAt_lt_len {S : Type}
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    {tr : ExecTrace} {i : Nat} {ls : DY.PersistentLocalState.LocalState S}
    (h : tr.getLocalStateAt S i = some ls) : i < tr.length := by
  by_contra hge
  unfold DY.ExecTrace.getLocalStateAt at h
  rw [at?_of_ge_sr (Nat.le_of_not_lt hge)] at h; cases h

private theorem trStateFields_projTRState (cfg : ProjCfg) (st : TRState) :
    trStateFields (projTRState cfg st) = (trStateFields st).map (projTerm cfg) := by
  simp only [trStateFields, projTRState, TermProjAlg.projDRState, List.map_append,
    List.map_cons, List.map_nil, List.flatMap_map, List.map_flatMap, TermProjAlg.projRecvChain]

private theorem trStateFields_safe_and_depth {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {st : TRState} (hs : TRStateSafe cfg trN tr0 st) (hd : maxDepthTRState st ≤ cfg.M)
    {f : DY.Bytes} (hf : f ∈ trStateFields st) :
    SafeTerm cfg f ∧ termDepth f ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows trN) f := by
  have hds := trState_field_depths hd
  rcases List.mem_append.mp hf with hbase | hrecv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs.1.1, hds.1, hs.1.2.2.1⟩
    · exact ⟨hs.2.1.1, hds.2.1, hs.2.1.2.2.1⟩
    · exact ⟨hs.2.2.1.1, hds.2.2.1, hs.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.1.1, hds.2.2.2.1, hs.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.1.1, hds.2.2.2.2.1, hs.2.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.2.1.1, hds.2.2.2.2.2.1, hs.2.2.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.2.2.1.1, hds.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1.2.2.1⟩
  · obtain ⟨c, hc, hcf⟩ := List.mem_flatMap.mp hrecv
    have hcs := hs.2.2.2.2.2.2.2 c hc
    have hcd := hds.2.2.2.2.2.2.2 c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl
    · exact ⟨hcs.1.1, hcd.1, hcs.1.2.2.1⟩
    · exact ⟨hcs.2.1, hcd.2, hcs.2.2.2.1⟩

private theorem stored_trState_in_prefixTerms {cfg : ProjCfg} {r0 : ProtocolSetup}
    {tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hNe0 : r0.alice ≠ r0.bob)
    (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hle0 : tr0_k ≤ tr0)
    {i : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hget : tr_k.getLocalStateAt TRState i = some ls) :
    DY.Comparse.serialize ({ ls with state := projTRState cfg ls.state } :
      DY.PersistentLocalState.LocalState TRState) ∈ prefixTerms r0 tr0 vis0 := by
  have hget0_k : tr0_k.getLocalStateAt TRState i =
      some { ls with state := projTRState cfg ls.state } := by
    rw [hr_k.trSt_eq i, hget]; rfl
  have hget0 : tr0.getLocalStateAt TRState i =
      some { ls with state := projTRState cfg ls.state } :=
    getLocalStateAt_le hle0 hget0_k
  have hi_lt : i < tr0.length := getLocalStateAt_lt_len hget0
  have hi_ge : (setupTrace r0).length ≤ i := by
    by_contra hlt
    have hnone := setupTrace_no_trState r0 hNe0 i
    unfold DY.ExecTrace.getLocalStateAt at hnone hget0
    rw [at?_of_le_sr hsetup0 (Nat.lt_of_not_le hlt)] at hget0
    rw [hnone] at hget0; cases hget0
  have hi_new : i ∈ newIndices (setupTrace r0) tr0 := by
    unfold newIndices
    rw [List.mem_range']; exact ⟨i - (setupTrace r0).length, by omega, by omega⟩
  have hmem_st : { ls with state := projTRState cfg ls.state } ∈ storedStates r0 tr0 :=
    List.mem_filterMap.mpr ⟨i, hi_new, hget0⟩
  unfold prefixTerms principalTerms
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem_st, rfl⟩)))

private theorem stored_trState_fields_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MemoProjectsToPrefix cfg r0 trN tr0 vis0 b)
    {i : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hget : tr_k.getLocalStateAt TRState i = some ls)
    {f : DY.Bytes} (hf : f ∈ trStateFields ls.state) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 f := by
  have hst_safe := hr_k.trSt_safe i ls hget
  have hst_dep : maxDepthTRState ls.state ≤ cfg.M :=
    hDepth.2.1 i ls (getLocalStateAt_le hleN hget)
  obtain ⟨hsf, hdf, hff⟩ := trStateFields_safe_and_depth hst_safe hst_dep hf
  have hFill : ∀ u, u.AttackerKnows tr_k → MemoProjectsToPrefix cfg r0 trN tr0 vis0 u :=
    fun u hu => memoProjects_attackerKnows hc hleN hBase hu
  refine memoProjects_of_projMemo hc hHyps hleN hFill f ?_ hsf hdf hff
  intro y hy _ _
  have hser_mem := stored_trState_in_prefixTerms (vis0 := vis0) hNe0 hsetup0 hr_k hle0 hget
  refine List.mem_flatMap.mpr ⟨_, hser_mem, ?_⟩
  refine serialize_localTR_field_memo_sub cfg.interp' cfg.S0 (projGhost cfg)
    { ls with state := projTRState cfg ls.state } ?_ y hy
  rw [trStateFields_projTRState]; exact List.mem_map.mpr ⟨f, hf, rfl⟩

/-- Induction invariant along `MatchesEventsAtKeygen`: every base attacker-known term and every
logged `SkippedKeyStored` seed on prefix trace `tr_k ≤ trN` satisfies `MemoProjectsToPrefix`. -/
private def BaseAndSkippedInv (cfg : ProjCfg) (r0 : ProtocolSetup)
    (trN tr0 : ExecTrace) (vis0 : List VisEntry) (tr_k : ExecTrace) : Prop :=
  (∀ b, tr_k.BaseAttackerKnows b → MemoProjectsToPrefix cfg r0 trN tr0 vis0 b) ∧
  (∀ i s pk n seed rIdx srcIdx,
    tr_k.getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 seed)

private theorem baseAttackerKnows_setupTr4 {a b : Participant} {m : DY.Bytes}
    (h : (setupTr4 a b).BaseAttackerKnows m) :
    m = DY.DiffieHellman.dhPk (randTerm 0 32) ∨
    m = DY.Signature.vk (randTerm 0 32) ∨
    m = DY.DiffieHellman.dhPk (randTerm 5 32) ∨
    m = DY.Signature.vk (randTerm 5 32) ∨
    m = DY.DiffieHellman.dhPk (randTerm 10 32) ∨
    m = DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
    m = DY.PQKem.kemPk (randTerm 16 64) ∨
    m = DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1 at h
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st,
    DY.Trace.BaseAttackerKnows_eq_1, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

private theorem baseAttackerKnows_appendGenSpk {tr : ExecTrace} {p : Participant}
    {ik : DY.Bytes} {m : DY.Bytes}
    (h : (appendGenSpk tr p ik).BaseAttackerKnows m) :
    tr.BaseAttackerKnows m ∨
    m = DY.DiffieHellman.dhPk (randTerm tr.length 32) ∨
    m = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
      (encodeEC (DY.DiffieHellman.dhPk (randTerm tr.length 32))) := by
  unfold appendGenSpk at h
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st] at h
  rcases h with h3 | h2 | h1
  · exact Or.inr (Or.inr h3)
  · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

private theorem baseAttackerKnows_appendGenPq {tr : ExecTrace} {p : Participant}
    {ik : DY.Bytes} {m : DY.Bytes}
    (h : (appendGenPq tr p ik).BaseAttackerKnows m) :
    tr.BaseAttackerKnows m ∨
    m = DY.PQKem.kemPk (randTerm tr.length 64) ∨
    m = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
      (encodeKEM (DY.PQKem.kemPk (randTerm tr.length 64))) := by
  unfold appendGenPq at h
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st] at h
  rcases h with h3 | h2 | h1
  · exact Or.inr (Or.inr h3)
  · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

private theorem setupTraceN_no_trEvent {cfg : ProjCfg}
    (hNe : cfg.ks.alice ≠ cfg.ks.bob) (hnA : cfg.ks.nA = 0)
    (hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0)
    (i : Nat) :
    (setupTraceN cfg.ks).getEventAt TREvent i = none := by
  rw [DY.Trace.getEventAt_eq_1]
  suffices h : ((setupTraceN cfg.ks).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none by
    simp [h]
  rw [setupTraceN_eq_explicit cfg.ks hNe hnA hnB]
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (e : E),
      (∀ ev : E, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj ev : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none) →
      (t.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none →
      ((t.append e).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none :=
    fun t e hnone ht => at?_append_none_sr hnone ht
  have hnot : ∀ (tr : ExecTrace) (p : Participant) (ik : DY.Bytes),
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none →
      ((appendGenSpk tr p ik).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none ∧
      ((appendGenPq tr p ik).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
    intro tr p ik hj
    unfold appendGenSpk appendGenPq
    constructor
    · repeat (apply hstep _ _ (fun _ => rfl))
      exact hj
    · repeat (apply hstep _ _ (fun _ => rfl))
      exact hj
  have h4 : ((setupTr4 cfg.ks.alice cfg.ks.bob).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
    unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
      Symbolic.Swarm.CREF.TR.setupTr1
    repeat (apply hstep _ _ (fun _ => rfl))
    exact at?_of_ge_sr (by simp [DY.Trace.length_eq_1])
  unfold setupTraceNExplicit
  cases hw : cfg.w.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hnot _ _ _ (hnot _ _ _ h4).1).2
  · simp only [↓reduceIte]
    have h5 : ((setupTr5 cfg.ks.alice cfg.ks.bob).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
      unfold setupTr5
      apply hstep _ _ (fun _ => rfl)
      apply hstep _ _ (fun _ => rfl)
      apply hstep _ _ (fun _ => rfl)
      apply hstep _ _ (fun _ => rfl)
      exact h4
    exact (hnot _ _ _ (hnot _ _ _ (hnot _ _ _ h5).2).1).2

private theorem baseAndSkippedInv_setup {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (setupTraceN cfg.ks) := by
  have hrl := projHyps_setup_rand_lens hHyps
  have hmp_r : ∀ ts n, (cfg.gN.σ ts n).length = 32 ∨ (cfg.gN.σ ts n).length = 64 →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 (randTerm ts n) :=
    fun ts n h => randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr h)
  have hmp0 := hmp_r 0 32 (Or.inl hrl.1)
  have hmp5 := hmp_r 5 32 (Or.inl hrl.2.1)
  have hmp10 := hmp_r 10 32 (Or.inl hrl.2.2.1)
  have hmp11 := hmp_r 11 64 (Or.inr hrl.2.2.2.1)
  have hmp16 := hmp_r 16 64 (Or.inr hrl.2.2.2.2.1)
  have hmp17 := hmp_r 17 64 (Or.inr hrl.2.2.2.2.2.1)
  have hmpA := hmp_r cfg.baseA 32 (Or.inl hrl.2.2.2.2.2.2.1)
  have hmpA1 := hmp_r (cfg.baseA + 1) 64 (Or.inr hrl.2.2.2.2.2.2.2.1)
  have hmpA6 := hmp_r (cfg.baseA + 6) 64 (Or.inr hrl.2.2.2.2.2.2.2.2.1)
  have hmpA7 := hmp_r (cfg.baseA + 7) 64 (Or.inr hrl.2.2.2.2.2.2.2.2.2.1)
  have hmp4 : ∀ m, (setupTr4 cfg.ks.alice cfg.ks.bob).BaseAttackerKnows m →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 m := by
    intro m hm
    rcases baseAttackerKnows_setupTr4 hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dhPk_memoProjects_of_sk hc hmp0
    · exact vk_memoProjects_of_sk hmp0
    · exact dhPk_memoProjects_of_sk hc hmp5
    · exact vk_memoProjects_of_sk hmp5
    · exact dhPk_memoProjects_of_sk hc hmp10
    · exact sign_memoProjects_of_args hmp5 hmp11
        (concat_memoProjects (literalToBytes_memoProjects _) (dhPk_memoProjects_of_sk hc hmp10))
    · exact kemPk_memoProjects_of_sk hmp16
    · exact sign_memoProjects_of_args hmp5 hmp17
        (concat_memoProjects (literalToBytes_memoProjects _) (kemPk_memoProjects_of_sk hmp16))
  refine ⟨fun b hb => ?_, fun i s pk n seed rIdx srcIdx hev => ?_⟩
  · rw [setupTraceN_eq_explicit cfg.ks hHyps.hNe hHyps.hnA hHyps.hnB] at hb
    unfold setupTraceNExplicit at hb
    cases hw : cfg.w.withOpk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb
      have hba : cfg.baseA = 22 := by simp [TermProjDefs.ProjCfg.baseA, hw]
      have hl4 : (setupTr4 cfg.ks.alice cfg.ks.bob).length = 22 :=
        SetupBridge.setupTr4_length _ _
      have hl1 : (appendGenSpk (setupTr4 cfg.ks.alice cfg.ks.bob) cfg.ks.alice (randTerm 0 32)).length = 28 := by
        simp [appendGenSpk, hl4, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rcases baseAttackerKnows_appendGenPq hb with h1 | hm | hm
      · rcases baseAttackerKnows_appendGenSpk h1 with h2 | hm' | hm'
        · exact hmp4 b h2
        · rw [hl4, ← hba] at hm'; subst hm'; exact dhPk_memoProjects_of_sk hc hmpA
        · rw [hl4, ← hba] at hm'; subst hm'
          exact sign_memoProjects_of_args hmp0 hmpA1
            (concat_memoProjects (literalToBytes_memoProjects _) (dhPk_memoProjects_of_sk hc hmpA))
      · rw [hl1] at hm; subst hm
        have : (28 : Nat) = cfg.baseA + 6 := by omega
        rw [this]; exact kemPk_memoProjects_of_sk hmpA6
      · rw [hl1] at hm; subst hm
        have h6 : (28 : Nat) = cfg.baseA + 6 := by omega
        have h7 : (28 + 1 : Nat) = cfg.baseA + 7 := by omega
        rw [h7, h6]
        exact sign_memoProjects_of_args hmp0 hmpA7
          (concat_memoProjects (literalToBytes_memoProjects _) (kemPk_memoProjects_of_sk hmpA6))
    · simp only [hw, ↓reduceIte] at hb
      have hba : cfg.baseA = 32 := by simp [TermProjDefs.ProjCfg.baseA, hw]
      have ⟨h22, h26, h27⟩ := hrl.2.2.2.2.2.2.2.2.2.2 hw
      have hmp22 := hmp_r 22 32 (Or.inl h22)
      have hmp26 := hmp_r 26 64 (Or.inr h26)
      have hmp27 := hmp_r 27 64 (Or.inr h27)
      have hl4 : (setupTr4 cfg.ks.alice cfg.ks.bob).length = 22 :=
        SetupBridge.setupTr4_length _ _
      have hl5 : (setupTr5 cfg.ks.alice cfg.ks.bob).length = 26 := by
        simp [setupTr5, hl4, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hl_ot : (appendGenPq (setupTr5 cfg.ks.alice cfg.ks.bob) cfg.ks.bob (randTerm 5 32)).length = 32 := by
        simp [appendGenPq, hl5, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hl_as : (appendGenSpk (appendGenPq (setupTr5 cfg.ks.alice cfg.ks.bob) cfg.ks.bob (randTerm 5 32))
          cfg.ks.alice (randTerm 0 32)).length = 38 := by
        simp [appendGenSpk, hl_ot, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rcases baseAttackerKnows_appendGenPq hb with h1 | hm | hm
      · rcases baseAttackerKnows_appendGenSpk h1 with h2 | hm' | hm'
        · rcases baseAttackerKnows_appendGenPq h2 with h3 | hm'' | hm''
          · unfold setupTr5 at h3
            simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
              baseAttackerKnows_append_ev, baseAttackerKnows_append_st] at h3
            rcases h3 with hm5 | h4
            · subst hm5; exact dhPk_memoProjects_of_sk hc hmp22
            · exact hmp4 b h4
          · rw [hl5] at hm''; subst hm''; exact kemPk_memoProjects_of_sk hmp26
          · rw [hl5] at hm''; subst hm''
            exact sign_memoProjects_of_args hmp5 hmp27
              (concat_memoProjects (literalToBytes_memoProjects _) (kemPk_memoProjects_of_sk hmp26))
        · rw [hl_ot] at hm'; subst hm'; rw [hba] at hmpA; exact dhPk_memoProjects_of_sk hc hmpA
        · rw [hl_ot] at hm'; subst hm'; rw [hba] at hmpA hmpA1
          exact sign_memoProjects_of_args hmp0 hmpA1
            (concat_memoProjects (literalToBytes_memoProjects _) (dhPk_memoProjects_of_sk hc hmpA))
      · rw [hl_as] at hm; subst hm
        have : (38 : Nat) = cfg.baseA + 6 := by omega
        rw [this]; exact kemPk_memoProjects_of_sk hmpA6
      · rw [hl_as] at hm; subst hm
        have h6 : (38 : Nat) = cfg.baseA + 6 := by omega
        have h7 : (38 + 1 : Nat) = cfg.baseA + 7 := by omega
        rw [h7, h6]
        exact sign_memoProjects_of_args hmp0 hmpA7
          (concat_memoProjects (literalToBytes_memoProjects _) (kemPk_memoProjects_of_sk hmpA6))
  · rw [setupTraceN_no_trEvent (cfg := cfg) hHyps.hNe hHyps.hnA hHyps.hnB i] at hev
    cases hev

/-! ### 4c. `Traceful` Step Analysis for `BaseAndSkippedInv` -/

private theorem run_bind_some_sr {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a => rw [hx] at h; exact ⟨a, rfl, h, rfl⟩

private theorem run_guard_some_sr {p : Prop} [Decidable p] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard p : Traceful Unit).run tr).1 = some u) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  by_cases hp : p
  · simp [_root_.guard, hp, DY.Traceful.run_pure]
  · simp [_root_.guard, hp, DY.Traceful.run_failure] at h

private theorem run_guardTrace_some_sr {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((guardTrace p).run tr).2.val = tr := by
  unfold guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  by_cases hp : p tr = true
  · simp [hp]
  · simp [hp] at h

private theorem run_receiveMessage_some_sr {i : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage i).run tr).1 = some m) :
    tr.getMessageSentAt i = some m ∧ ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind] at h ⊢
  have hge : (DY.getEntry i : Traceful DY.Network.ExecEntryT).run tr =
      ((tr.at? i : Option DY.Network.ExecEntryT), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge] at h ⊢; dsimp only at h ⊢
  cases hat : (tr.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; dsimp only at h ⊢
    rw [DY.Traceful.run_pure] at h ⊢
    injection h with hm; subst hm
    exact ⟨by rw [DY.Trace.getMessageSentAt_eq_1, hat], rfl⟩

private theorem run_getLocalState_some_sr {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {p : Participant} {i : Nat} {tr : ExecTrace} {st : S}
    (h : ((DY.PersistentLocalState.getLocalState p i : Traceful S).run tr).1 = some st) :
    tr.getLocalStateAt S i = some ⟨p, st⟩ ∧
    ((DY.PersistentLocalState.getLocalState p i : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind] at h ⊢
  have hgs : ((DY.PersistentGlobalState.getGlobalState i :
      Traceful (DY.PersistentLocalState.LocalState S)).run tr) =
      ((tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).map (·.st), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind]
    have hge : (DY.getEntry i : Traceful (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).run tr =
        ((tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState S))), ⟨tr, DY.Trace.le_refl tr⟩) := by
      rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge]
    cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))) <;> simp [DY.Traceful.run_pure]
  rw [hgs] at h ⊢; dsimp only at h ⊢
  cases hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; simp only [Option.map_some] at h ⊢
    by_cases hp : e.st.participant = p
    · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
        Option.some.injEq] at h ⊢
      subst h
      refine ⟨?_, trivial⟩
      unfold DY.ExecTrace.getLocalStateAt; rw [hat]
      cases hs : e.st with
      | mk q s => rw [hs] at hp; dsimp only at hp; subst hp; simp [hs]
    · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h
      cases h

private theorem run_getKey_some_sr {p : Participant} {i : Nat} {k : KeyKind}
    {tr : ExecTrace} {sk : DY.Bytes}
    (h : ((getKey p i k).run tr).1 = some sk) :
    tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩ ∧
    ((getKey p i k).run tr).2.val = tr := by
  unfold getKey at h ⊢
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr h
  obtain ⟨hget, htr_g⟩ := run_getLocalState_some_sr h1
  rw [htr_g] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
  obtain ⟨hk, htr_k⟩ := run_guard_some_sr h3
  rw [htr_k] at h4 htr2
  rw [DY.Traceful.run_pure] at h4 htr2
  injection h4 with hsk; subst hsk
  cases st; dsimp only at hk; subst hk
  exact ⟨hget, htr1.trans htr2⟩

private theorem run_lookupIdentity_some_sr {p : Participant} {i : Nat} {tr : ExecTrace}
    {res : DY.Bytes × DY.Bytes}
    (h : ((lookupIdentity p i).run tr).1 = some res) :
    (∃ hon, tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p res.1 res.2 hon)) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity at h ⊢
  rw [DY.Traceful.run_bind] at h ⊢
  have hge : (DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr =
      ((tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge] at h ⊢; dsimp only at h ⊢
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; dsimp only at h ⊢
    cases hev : e.ev with
    | IdentityRegistered p' ik vk hon =>
      rw [hev] at h; dsimp only at h ⊢
      by_cases hp : p' = p
      · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
          Option.some.injEq] at h ⊢
        subst h
        exact ⟨⟨hon, by rw [DY.Trace.getEventAt_eq_1, hat]; dsimp only; rw [hev, hp]⟩, trivial⟩
      · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h
        cases h
    | _ => rw [hev] at h; dsimp only at h; rw [DY.Traceful.run_failure] at h; cases h

private theorem run_receiveSignalMsg_some_sr {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (h : ((receiveSignalMsg msgIdx).run tr).1 = some msg) :
    (∃ raw, tr.getMessageSentAt msgIdx = some raw ∧ parseTrSignalMsg raw = some msg) ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg at h ⊢
  obtain ⟨raw, h1, h2, htr1⟩ := run_bind_some_sr h
  obtain ⟨hnet, htr_n⟩ := run_receiveMessage_some_sr h1
  rw [htr_n] at h2 htr1
  cases hp : parseTrSignalMsg raw with
  | none => rw [hp, DY.Traceful.run_failure] at h2; cases h2
  | some m =>
    rw [hp] at h2 htr1; dsimp only at h2 htr1
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
    obtain ⟨_, htr_g⟩ := run_guard_some_sr h3
    rw [htr_g] at h4 htr2
    rw [DY.Traceful.run_pure] at h4 htr2
    injection h4 with hm; subst hm
    exact ⟨⟨raw, hnet, hp⟩, htr1.trans htr2⟩

private theorem run_genRand_eq_sr (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n).run tr).2.val = tr.append (RndE n) := by
  simp [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure, randTerm, RndE]

private theorem run_sendMessage_eq_sr (m : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage m).run tr).2.val = tr.append (NetE m) := by
  simp [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, NetE]

private theorem run_logEvent_eq_sr {Ev : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev) := by
  simp [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]

private theorem run_storeLocalState_eq_sr {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (st : S) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState p st).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState p st).run tr).2.val =
      tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S)) := by
  simp [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]

private theorem run_traceLength_eq_sr (tr : ExecTrace) :
    (DY.Libsignal.TripleRatchet.traceLength.run tr).1 = some tr.length ∧
    (DY.Libsignal.TripleRatchet.traceLength.run tr).2.val = tr := by
  simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]

private theorem getEventAt_append_other {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ e : E, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none)
    {tr : ExecTrace} {e : E} {i : Nat} {ev : TREvent}
    (h : (tr.append e).getEventAt TREvent i = some ev) :
    tr.getEventAt TREvent i = some ev := by
  rw [DY.Trace.getEventAt_eq_1] at h ⊢
  cases hat : ((tr.append e).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
  | none => rw [hat] at h; cases h
  | some x =>
    rw [hat] at h
    rcases at?_append_cases hat with ⟨_, htr⟩ | ⟨_, hproj⟩
    · rw [htr]; exact h
    · rw [hnone e] at hproj; cases hproj

private theorem baseAndSkippedInv_append_rnd {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} (n : Nat)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (tr.append (RndE n)) :=
  ⟨fun b hb => h.1 b ((baseAttackerKnows_append_rnd tr n b).mp hb),
   fun i s pk cnt seed rIdx srcIdx hev =>
     h.2 i s pk cnt seed rIdx srcIdx (getEventAt_append_other (fun _ => rfl) hev)⟩

private theorem baseAndSkippedInv_append_pqEv {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} (ev : PQXDHEvent)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (tr.append (EvE ev)) :=
  ⟨fun b hb => h.1 b ((baseAttackerKnows_append_ev tr ev b).mp hb),
   fun i s pk cnt seed rIdx srcIdx hev =>
     h.2 i s pk cnt seed rIdx srcIdx (getEventAt_append_other (fun _ => rfl) hev)⟩

private theorem baseAndSkippedInv_append_cEv {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} (ev : ComposedEvent)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)) :=
  ⟨fun b hb => h.1 b ((baseAttackerKnows_append_cEv tr ev b).mp hb),
   fun i s pk cnt seed rIdx srcIdx hev =>
     h.2 i s pk cnt seed rIdx srcIdx (getEventAt_append_other (fun _ => rfl) hev)⟩

private theorem baseAndSkippedInv_append_trSt {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} (p : Participant) (st : TRState)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      (tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) :=
  ⟨fun b hb => h.1 b ((baseAttackerKnows_append_trSt tr p st b).mp hb),
   fun i s pk cnt seed rIdx srcIdx hev =>
     h.2 i s pk cnt seed rIdx srcIdx (getEventAt_append_other (fun _ => rfl) hev)⟩

private theorem baseAndSkippedInv_append_net {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} {m : DY.Bytes}
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr)
    (hm : MemoProjectsToPrefix cfg r0 trN tr0 vis0 m) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (tr.append (NetE m)) :=
  ⟨fun b hb => by
      rcases (baseAttackerKnows_append_net tr m b).mp hb with rfl | h'
      · exact hm
      · exact h.1 b h',
   fun i s pk cnt seed rIdx srcIdx hev =>
     h.2 i s pk cnt seed rIdx srcIdx (getEventAt_append_other (fun _ => rfl) hev)⟩

private theorem baseAndSkippedInv_append_trEv {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} {ev : TREvent}
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr)
    (hev_ok : ∀ s pk n seed rIdx srcIdx,
      ev = .SkippedKeyStored s pk n seed rIdx srcIdx →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 seed) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)) := by
  refine ⟨fun b hb => h.1 b ((baseAttackerKnows_append_trEv tr ev b).mp hb),
    fun i s pk cnt seed rIdx srcIdx hev => ?_⟩
  rw [DY.Trace.getEventAt_eq_1] at hev
  cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).at? i :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
  | none => rw [hat] at hev; cases hev
  | some x =>
    rw [hat] at hev
    rcases at?_append_cases hat with ⟨_, htr⟩ | ⟨_, hproj⟩
    · exact h.2 i s pk cnt seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, htr]; exact hev)
    · rcases x with ⟨ev'⟩
      have h_eq : (some ⟨ev⟩ : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev'⟩ := hproj
      have hev' : ev = ev' := congrArg DY.ProtocolEvent.ExecEntryT.ev (Option.some.inj h_eq)
      subst hev'
      simp only [Option.some.injEq] at hev
      exact hev_ok s pk cnt seed rIdx srcIdx hev

private theorem baseAndSkippedInv_logSkippedKeys {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry}
    (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      BaseAndSkippedInv cfg r0 trN tr0 vis0 tr →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 ck →
      BaseAndSkippedInv cfg r0 trN tr0 vis0
        ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).2.val
  | 0, _, _, tr, hinv, _ => by
    simp only [logSkippedKeys, DY.Traceful.run_pure]; exact hinv
  | k + 1, ck, n, tr, hinv, hck => by
    simp only [logSkippedKeys, DY.Traceful.run_bind]
    have ⟨h1, h2⟩ := run_logEvent_eq_sr (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) tr
    cases hrun : (DY.ProtocolEvent.logEvent
        (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx)).run tr with
    | mk o tr1 =>
      rcases tr1 with ⟨tr1_v, htr1_le⟩
      rw [hrun] at h1 h2; dsimp only at h1 h2 ⊢
      rcases h1 with rfl; rcases h2 with rfl
      refine baseAndSkippedInv_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _ ?_
        (kdfCk_memoProjects hck).1
      refine baseAndSkippedInv_append_trEv hinv ?_
      intro _ _ _ seed _ _ heq; injection heq with _ _ _ hseed _ _; subst hseed
      exact (kdfCk_memoProjects hck).2

private theorem rawMsg_fields_memoProjects {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hleN : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MemoProjectsToPrefix cfg r0 trN tr0 vis0 b)
    {msgIdx : Nat} {raw : DY.Bytes} {msg : TRSignalMsg}
    (hnet : tr_k.getMessageSentAt msgIdx = some raw)
    (hp : parseTrSignalMsg raw = some msg) :
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg.ratchetKey ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg.pqRatchet := by
  have hk_raw : raw.AttackerKnows tr_k :=
    DY.Trace.MessageSentAt_implies_AttackerKnows tr_k raw msgIdx
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt raw msgIdx tr_k).mpr hnet)
  obtain ⟨hcat, x, hwire, hrk, _, hpq⟩ := parseTrSignalMsg_subterms hp
  rw [hcat] at hk_raw
  have hk_wire : msg.wire.AttackerKnows tr_k := by
    refine DY.Bytes.AttackerKnows.prove DY.Concat.splitLeft.attackerKnowledge msg.wire tr_k ?_
    rw [DY.Concat.splitLeft.attackerKnowledge_pred]
    exact ⟨DY.Concat.concat msg.wire msg.mac, msg.mac, msg.wire.length,
      (DY.Concat.split_concat msg.wire msg.mac).symm, hk_raw⟩
  rw [hwire] at hk_wire
  have ⟨hk_rk, _, hk_pq⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr_k hk_wire
  rw [hrk] at hk_rk; rw [hpq] at hk_pq
  exact ⟨memoProjects_attackerKnows hc hleN hBase hk_rk,
         memoProjects_attackerKnows hc hleN hBase hk_pq⟩

private theorem baseAndSkippedInv_decryptInMemory {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp)
    {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {p : PendingDecrypt}
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hst0_rk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st0.rk)
    (hst0_dhs : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st0.dhs)
    (hst0_spqr : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st0.spqr)
    (hst0_recv : ∀ c ∈ st0.recv, MemoProjectsToPrefix cfg r0 trN tr0 vis0 c.chainKey)
    (hmsg_rk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg.ratchetKey)
    (hmsg_pq : MemoProjectsToPrefix cfg r0 trN tr0 vis0 msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr_k).1 = some p) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr_k).2.val ∧
    MemoProjectsToPrefix cfg r0 trN tr0 vis0 p.c.chainKey := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some_sr hrun
  -- Analyze ensureReceiverChain
  have hens : BaseAndSkippedInv cfg r0 trN tr0 vis0
        ((ensureReceiverChain st0 msg.ratchetKey).run tr_k).2.val ∧
      st.spqr = st0.spqr ∧
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 c.chainKey := by
    unfold ensureReceiverChain at h1 ⊢
    cases hfind : findRecvChain st0.recv msg.ratchetKey with
    | some c0 =>
      rw [hfind] at h1; dsimp only at h1 ⊢
      rw [DY.Traceful.run_pure] at h1 ⊢
      injection h1 with heq
      have hst_eq : st = st0 := (congrArg Prod.fst heq).symm
      have hc_eq : c = c0 := (congrArg (fun x => x.2.1) heq).symm
      subst hst_eq; subst hc_eq
      have hmem : c ∈ st.recv := List.mem_of_find?_eq_some hfind
      exact ⟨hinv, rfl, hst0_recv c hmem⟩
    | none =>
      rw [hfind] at h1; dsimp only at h1 ⊢
      obtain ⟨⟨st', c'⟩, hd1, hd2, htrd⟩ := run_bind_some_sr h1
      rw [DY.Traceful.run_pure] at hd2 htrd
      injection hd2 with heq
      have hst_eq : st = st' := (congrArg Prod.fst heq).symm
      have hc_eq : c = c' := (congrArg (fun x => x.2.1) heq).symm
      subst hst_eq; subst hc_eq
      unfold dhRatchetStep at hd1 htrd
      cases hrhs : recvHalfStep st0.toDRState msg.ratchetKey with
      | none => rw [hrhs, DY.Traceful.run_failure] at hd1; cases hd1
      | some rc =>
        rw [hrhs] at hd1 htrd; dsimp only at hd1 htrd
        obtain ⟨dhs', hr1, hr2, htrr⟩ := run_bind_some_sr hd1
        have ⟨hg1, hg2⟩ := run_genRand_eq_sr 32 tr_k
        rw [hg1] at hr1; injection hr1 with hdhs_eq; subst hdhs_eq
        rw [hg2] at hr2 htrr
        rw [DY.Traceful.run_pure] at hr2 htrr
        injection hr2 with hpair
        have hst_spqr : st.spqr = st0.spqr :=
          (congrArg (fun x => x.1.spqr) hpair).symm
        have hc_def : c = rc.2 := (congrArg Prod.snd hpair).symm
        have htr_eq : ((do let __x ← dhRatchetStep st0 msg.ratchetKey; pure (__x.1, __x.2, true)).run tr_k).2.val =
            tr_k.append (RndE 32) := by
          unfold dhRatchetStep; rw [hrhs]; dsimp only
          exact htrd.trans htrr
        rw [htr_eq]
        unfold recvHalfStep at hrhs
        split at hrhs; cases hrhs
        injection hrhs with hrc_eq; rw [← hrc_eq] at hc_def; dsimp only at hc_def
        refine ⟨baseAndSkippedInv_append_rnd 32 hinv, hst_spqr, ?_⟩
        rw [hc_def]; dsimp only
        exact (createChain_memoProjects hc hst0_rk hmsg_rk hst0_dhs).2
  set tr1 := ((ensureReceiverChain st0 msg.ratchetKey).run tr_k).2.val
  dsimp only at h2 htr1
  cases hcon : consumeMessageKey c msg.counter with
  | none => rw [hcon, DY.Traceful.run_failure] at h2; cases h2
  | some sc =>
    rw [hcon] at h2 htr1; dsimp only at h2 htr1
    cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hsp, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rw [hsp] at h2 htr1; dsimp only at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
      have ⟨hs1, hs2⟩ := run_sendMessage_eq_sr sk.2 tr1
      rw [hs2] at h4 htr2
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some_sr h4
      obtain ⟨_, htr_pq⟩ := run_receiveMessage_some_sr h5
      rw [htr_pq] at h6 htr3
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some_sr h6
      have htr_vm : ((verifyMacAndDecrypt st msg pqSalt sc.1).run (tr1.append (NetE sk.2))).2.val =
          tr1.append (NetE sk.2) := by
        unfold verifyMacAndDecrypt at h7 ⊢
        obtain ⟨_, hv1, hv2, htrv⟩ := run_bind_some_sr h7
        obtain ⟨_, htr_vg⟩ := run_guard_some_sr hv1
        rw [htr_vg] at hv2 htrv
        rw [htrv]
        simp [liftM, monadLift, MonadLift.monadLift, DY.Traceful.run_mk]
      rw [htr_vm] at h8 htr4
      rw [DY.Traceful.run_pure] at h8 htr4
      injection h8 with hp_eq; subst hp_eq
      rw [htr1, htr2, htr3, htr4]
      refine ⟨baseAndSkippedInv_append_net hens.1 ?_, hens.2.2⟩
      exact spqrRecv_key_memoProjects hsp (hens.2.1 ▸ hst0_spqr) hmsg_pq

private theorem baseAndSkippedInv_pendingLogRatchet {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry} (p : PendingDecrypt) (me : Participant)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 ((p.logRatchet me).run tr).2.val := by
  unfold PendingDecrypt.logRatchet
  split
  · rw [DY.Traceful.run_bind]
    have ⟨h1, h2⟩ := run_logEvent_eq_sr
      (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) tr
    cases hr : (DY.ProtocolEvent.logEvent
        (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))).run tr with
    | mk o tr1 =>
      rcases tr1 with ⟨tr1_v, htr1_le⟩
      rw [hr] at h1 h2; dsimp only at h1 h2 ⊢; rcases h1 with rfl; rcases h2 with rfl
      have h4 := (run_logEvent_eq_sr
        (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
        (tr.append (⟨TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)⟩ :
          DY.ProtocolEvent.ExecEntryT TREvent))).2
      rw [h4]
      exact baseAndSkippedInv_append_trEv
        (baseAndSkippedInv_append_trEv h (fun _ _ _ _ _ _ hc => by cases hc))
        (fun _ _ _ _ _ _ hc => by cases hc)
  · rw [DY.Traceful.run_pure]; exact h

private theorem baseAndSkippedInv_pendingCommit {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr : ExecTrace} {vis0 : List VisEntry}
    (p : PendingDecrypt) (me : Participant) (parentIdx : Option Nat)
    (h : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr)
    (hck : MemoProjectsToPrefix cfg r0 trN tr0 vis0 p.c.chainKey) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 ((p.commit me parentIdx).run tr).2.val := by
  have htail : ∀ (lin : Nat) (tr' : ExecTrace),
      BaseAndSkippedInv cfg r0 trN tr0 vis0 tr' →
      BaseAndSkippedInv cfg r0 trN tr0 vis0
        ((do
          logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin
            p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
          DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
          logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt
            p.msg.counter p.c.rIdx lin
            { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr').2.val := by
    intro lin tr' h'
    rw [DY.Traceful.run_bind]
    have hlog := baseAndSkippedInv_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey
      p.c.rIdx lin (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr' h' hck
    cases hr1 : (logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin
        p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run tr' with
    | mk o1 tr1 =>
      rw [hr1] at hlog; dsimp only at hlog ⊢
      cases o1 with
      | none => exact hlog
      | some _ =>
        dsimp only; rw [DY.Traceful.run_bind]
        have ⟨he1, he2⟩ := run_logEvent_eq_sr
          (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext) tr1.val
        cases hr2 : (DY.ProtocolEvent.logEvent
            (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)).run tr1.val with
        | mk o2 tr2 =>
          rcases tr2 with ⟨tr2_v, htr2_le⟩
          rw [hr2] at he1 he2; dsimp only at he1 he2 ⊢; rcases he1 with rfl; rcases he2 with rfl
          dsimp only; unfold logMessageKeyAndStore; rw [DY.Traceful.run_bind]
          have ⟨hm1, hm2⟩ := run_logEvent_eq_sr
            (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt
              p.msg.counter p.c.rIdx lin)
            (tr1.val.append (⟨TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext⟩ :
              DY.ProtocolEvent.ExecEntryT TREvent))
          cases hr3 : (DY.ProtocolEvent.logEvent
              (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt
                p.msg.counter p.c.rIdx lin)).run
              (tr1.val.append (⟨TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext⟩ :
                DY.ProtocolEvent.ExecEntryT TREvent)) with
          | mk o3 tr3 =>
            rcases tr3 with ⟨tr3_v, htr3_le⟩
            rw [hr3] at hm1 hm2; dsimp only at hm1 hm2 ⊢; rcases hm1 with rfl; rcases hm2 with rfl
            dsimp only
            rw [(run_storeLocalState_eq_sr me _ _).2]
            exact baseAndSkippedInv_append_trSt _ _
              (baseAndSkippedInv_append_trEv
                (baseAndSkippedInv_append_trEv hlog (fun _ _ _ _ _ _ hc => by cases hc))
                (fun _ _ _ _ _ _ hc => by cases hc))
  unfold PendingDecrypt.commit
  cases parentIdx with
  | some pIdx => exact htail pIdx tr h
  | none =>
    rw [DY.Traceful.run_bind]
    have ⟨ht1, ht2⟩ := run_traceLength_eq_sr tr
    cases htl : DY.Libsignal.TripleRatchet.traceLength.run tr with
    | mk o tr1 =>
      rcases tr1 with ⟨tr1_v, htr1_le⟩
      rw [htl] at ht1 ht2; dsimp only at ht1 ht2 ⊢; rcases ht1 with rfl; rcases ht2 with rfl
      exact htail _ tr1_v h

private theorem stepIn_next_eq_sr (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq_sr (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem baseAndSkippedInv_aliceStart {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp)
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr_k = true)
    (hle_next : (Step.aliceStart a b idStateIdx regIdxB h).next tr_k ≤ trN)
    (hlen1 : (cfg.gN.σ tr_k.length 32).length = 32)
    (hlen2 : (cfg.gN.σ (tr_k.length + 1) 32).length = 32) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 ((Step.aliceStart a b idStateIdx regIdxB h).next tr_k) := by
  have hok' : ((aliceStart a b idStateIdx regIdxB h).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hle_k : tr_k ≤ trN := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_next
  have hnext_eq : (Step.aliceStart a b idStateIdx regIdxB h).next tr_k =
      ((aliceStart a b idStateIdx regIdxB h).run tr_k).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq_sr DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr_k
  rw [hnext_eq] at hle_next ⊢
  unfold aliceStart at hrun
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some_sr hrun
  -- Analyze aliceHandshake
  have hah : ∃ pqpk : DY.Bytes,
      tr_k.getMessageSentAt h.pqpk = some pqpk ∧
      o.ek = DY.DiffieHellman.dhPk (randTerm tr_k.length 32) ∧
      o.ct = (DY.PQKem.kemEncap pqpk (randTerm (tr_k.length + 1) 32)).1 ∧
      ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
        (tr_k.append (RndE 32)).append (RndE 32) := by
    unfold aliceHandshake at h1 ⊢
    obtain ⟨ikA, ha1, ha2, hta1⟩ := run_bind_some_sr h1
    rw [(run_getKey_some_sr ha1).2] at ha2 hta1
    obtain ⟨⟨ikB, vkB⟩, ha3, ha4, hta2⟩ := run_bind_some_sr ha2
    rw [(run_lookupIdentity_some_sr ha3).2] at ha4 hta2
    obtain ⟨spk, ha5, ha6, hta3⟩ := run_bind_some_sr ha4
    rw [(run_receiveMessage_some_sr ha5).2] at ha6 hta3
    obtain ⟨spkSig, ha7, ha8, hta4⟩ := run_bind_some_sr ha6
    rw [(run_receiveMessage_some_sr ha7).2] at ha8 hta4
    obtain ⟨pqpk, ha9, ha10, hta5⟩ := run_bind_some_sr ha8
    obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some_sr ha9
    rw [hpq_t] at ha10 hta5
    obtain ⟨pqpkSig, ha11, ha12, hta6⟩ := run_bind_some_sr ha10
    rw [(run_receiveMessage_some_sr ha11).2] at ha12 hta6
    obtain ⟨_, ha13, ha14, hta7⟩ := run_bind_some_sr ha12
    rw [(run_guard_some_sr ha13).2] at ha14 hta7
    obtain ⟨_, ha15, ha16, hta8⟩ := run_bind_some_sr ha14
    rw [(run_guard_some_sr ha15).2] at ha16 hta8
    obtain ⟨opk, ha18, hta9⟩ : ∃ opk : Option DY.Bytes,
        ((do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
            DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).1 = some o ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
          ((do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
              DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val := by
      have hprefix : ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
          ((do
            let opk ← match h.opk with
              | some i => do pure (some (← DY.Network.receiveMessage i))
              | none => pure none
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
              DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val :=
        hta1.trans (hta2.trans (hta3.trans (hta4.trans (hta5.trans (hta6.trans (hta7.trans hta8))))))
      cases hopk_h : h.opk with
      | none =>
        rw [hopk_h] at ha16 hprefix; dsimp only at ha16 hprefix
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at ha16 hprefix
        exact ⟨none, ha16, hprefix⟩
      | some i =>
        rw [hopk_h] at ha16 hprefix; dsimp only at ha16 hprefix
        obtain ⟨ov, ho1, ho2, hto1⟩ := run_bind_some_sr ha16
        rw [(run_receiveMessage_some_sr ho1).2] at ho2 hto1
        exact ⟨some ov, ho2, hprefix.trans hto1⟩
    obtain ⟨ek, ha19, ha20, hta10⟩ := run_bind_some_sr ha18
    have ⟨he1, he2⟩ := run_genRand_eq_sr 32 tr_k
    rw [he1] at ha19; injection ha19 with hek_eq; subst hek_eq
    rw [he2] at ha20 hta10
    obtain ⟨_, ha21, ha22, hta11⟩ := run_bind_some_sr ha20
    rw [(run_guard_some_sr ha21).2] at ha22 hta11
    obtain ⟨_, ha23, ha24, hta12⟩ := run_bind_some_sr ha22
    rw [(run_guard_some_sr ha23).2] at ha24 hta12
    obtain ⟨ent, ha25, ha26, hta13⟩ := run_bind_some_sr ha24
    have ⟨hn1, hn2⟩ := run_genRand_eq_sr 32 (tr_k.append (RndE 32))
    rw [hn1] at ha25; injection ha25 with hent_eq; subst hent_eq
    have hl1 : (tr_k.append (RndE 32)).length = tr_k.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hl1] at ha26 hta13
    rw [hn2] at ha26 hta13
    rw [DY.Traceful.run_pure] at ha26 hta13
    injection ha26 with ho_eq; subst ho_eq
    refine ⟨pqpk, hpq_net, rfl, rfl, ?_⟩
    exact hta9.trans (hta10.trans (hta11.trans (hta12.trans hta13)))
  obtain ⟨pqpk, hpq_net, hek_eq, hct_eq, hah_tr⟩ := hah
  rw [hah_tr] at h2 htr1
  obtain ⟨dhsA, h3, h4, htr2⟩ := run_bind_some_sr h2
  have ⟨hd1, hd2⟩ := run_genRand_eq_sr 32 ((tr_k.append (RndE 32)).append (RndE 32))
  rw [hd1] at h3; injection h3 with hd_eq; subst hd_eq
  rw [hd2] at h4 htr2
  obtain ⟨_, h5, h6, htr3⟩ := run_bind_some_sr h4
  rw [(run_sendMessage_eq_sr o.ek _).2] at h6 htr3
  obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sr h6
  rw [(run_sendMessage_eq_sr o.ct _).2] at h8 htr4
  obtain ⟨doneIdx, h9, h10, htr5⟩ := run_bind_some_sr h8
  rw [(run_traceLength_eq_sr _).2] at h10 htr5
  obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sr h10
  rw [(run_logEvent_eq_sr _ _).2] at h12 htr6
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sr h12
  rw [(run_logEvent_eq_sr _ _).2] at h14 htr7
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sr h14
  rw [(run_logEvent_eq_sr _ _).2] at h16 htr8
  rw [(run_storeLocalState_eq_sr _ _ _).2] at htr8
  have htr_final : ((aliceStart a b idStateIdx regIdxB h).run tr_k).2.val =
      (((((((((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)).append
        (NetE o.ct)).append (EvE _)).append (⟨_⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
        (⟨_⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).append
        (⟨⟨a, _⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) :=
    htr1.trans (htr2.trans (htr3.trans (htr4.trans (htr5.trans (htr6.trans (htr7.trans htr8))))))
  rw [htr_final] at hle_next ⊢
  have hct_knows : o.ct.AttackerKnows trN := by
    set t_pre := (((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)
    have hle_ct : t_pre.append (NetE o.ct) ≤ trN := by
      refine DY.Trace.le_trans _ _ _ ?_ hle_next
      exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))
    have hmsg_ct : (t_pre.append (NetE o.ct)).getMessageSentAt t_pre.length = some o.ct := by
      rw [DY.Trace.getMessageSentAt_eq_1, at?_append_eq]
    exact DY.Bytes.AttackerKnows_le _ _ trN hle_ct
      (DY.Trace.MessageSentAt_implies_AttackerKnows _ o.ct t_pre.length
        ((DY.Trace.MessageSentAt_eq_getMessageSentAt o.ct t_pre.length _).mpr hmsg_ct))
  have hmp_ek : MemoProjectsToPrefix cfg r0 trN tr0 vis0 o.ek := by
    rw [hek_eq]
    exact dhPk_memoProjects_of_sk hc (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hlen1)))
  have hmp_pqpk : MemoProjectsToPrefix cfg r0 trN tr0 vis0 pqpk :=
    memoProjects_attackerKnows hc hle_k hinv.1
      (DY.Trace.MessageSentAt_implies_AttackerKnows tr_k pqpk h.pqpk
        ((DY.Trace.MessageSentAt_eq_getMessageSentAt pqpk h.pqpk tr_k).mpr hpq_net))
  have hmp_ct : MemoProjectsToPrefix cfg r0 trN tr0 vis0 o.ct := by
    intro y hy hcol
    rw [hct_eq] at hy
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN
      ({ pk := pqpk, entropy := randTerm (tr_k.length + 1) 32 } :
        DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_kemEncap_eq] at hy
    split at hy
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h1 | h2
      · exact absurd (by rwa [hct_eq] at hct_knows) hcol.2.1
      · exact hmp_pqpk y h1 hcol
      · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hlen2)) y h2 hcol
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hy
      rcases hy with h1 | h2
      · exact hmp_pqpk y h1 hcol
      · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hlen2)) y h2 hcol
  exact baseAndSkippedInv_append_trSt _ _
    (baseAndSkippedInv_append_cEv _
      (baseAndSkippedInv_append_trEv
        (baseAndSkippedInv_append_pqEv _
          (baseAndSkippedInv_append_net
            (baseAndSkippedInv_append_net
              (baseAndSkippedInv_append_rnd 32
                (baseAndSkippedInv_append_rnd 32
                  (baseAndSkippedInv_append_rnd 32 hinv)))
              hmp_ek)
            hmp_ct))
        (fun _ _ _ _ _ _ hc => by cases hc)))

private theorem aliceStart_newRandoms_lens {cfg : ProjCfg} {tr_k : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    {visN : List VisEntry}
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr_k = true)
    (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN)
    (hvis_sub : ∀ u ∈ stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false, u ∈ visN) :
    (cfg.gN.σ tr_k.length 32).length = 32 ∧
    (cfg.gN.σ (tr_k.length + 1) 32).length = 32 := by
  have hok' : ((aliceStart a b idStateIdx regIdxB h).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext_eq : (Step.aliceStart a b idStateIdx regIdxB h).next tr_k =
      ((aliceStart a b idStateIdx regIdxB h).run tr_k).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq_sr DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr_k
  -- Extract the exact shape of tr_next
  unfold aliceStart at hrun
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some_sr hrun
  have hah_tr : ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
      (tr_k.append (RndE 32)).append (RndE 32) := by
    unfold aliceHandshake at h1 ⊢
    obtain ⟨ikA, ha1, ha2, hta1⟩ := run_bind_some_sr h1
    rw [(run_getKey_some_sr ha1).2] at ha2 hta1
    obtain ⟨⟨ikB, _⟩, ha3, ha4, hta2⟩ := run_bind_some_sr ha2
    rw [(run_lookupIdentity_some_sr ha3).2] at ha4 hta2
    obtain ⟨spk, ha5, ha6, hta3⟩ := run_bind_some_sr ha4
    rw [(run_receiveMessage_some_sr ha5).2] at ha6 hta3
    obtain ⟨_, ha7, ha8, hta4⟩ := run_bind_some_sr ha6
    rw [(run_receiveMessage_some_sr ha7).2] at ha8 hta4
    obtain ⟨pqpk, ha9, ha10, hta5⟩ := run_bind_some_sr ha8
    rw [(run_receiveMessage_some_sr ha9).2] at ha10 hta5
    obtain ⟨_, ha11, ha12, hta6⟩ := run_bind_some_sr ha10
    rw [(run_receiveMessage_some_sr ha11).2] at ha12 hta6
    obtain ⟨_, ha13, ha14, hta7⟩ := run_bind_some_sr ha12
    rw [(run_guard_some_sr ha13).2] at ha14 hta7
    obtain ⟨_, ha15, ha16, hta8⟩ := run_bind_some_sr ha14
    rw [(run_guard_some_sr ha15).2] at ha16 hta8
    obtain ⟨opk, ha18, hta9⟩ : ∃ opk : Option DY.Bytes,
        ((do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
            DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).1 = some o ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
        ((do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
            DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val := by
      have hprefix : ((aliceHandshake a b idStateIdx regIdxB h).run tr_k).2.val =
          ((do
            let opk ← match h.opk with
              | some i => do pure (some (← DY.Network.receiveMessage i))
              | none => pure none
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } :
              DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val :=
        hta1.trans (hta2.trans (hta3.trans (hta4.trans (hta5.trans (hta6.trans (hta7.trans hta8))))))
      cases hopk_h : h.opk with
      | none =>
        rw [hopk_h] at ha16 hprefix; dsimp only at ha16 hprefix
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at ha16 hprefix
        exact ⟨none, ha16, hprefix⟩
      | some i =>
        rw [hopk_h] at ha16 hprefix; dsimp only at ha16 hprefix
        obtain ⟨ov, ho1, ho2, hto1⟩ := run_bind_some_sr ha16
        rw [(run_receiveMessage_some_sr ho1).2] at ho2 hto1
        exact ⟨some ov, ho2, hprefix.trans hto1⟩
    obtain ⟨_, ha19, ha20, hta10⟩ := run_bind_some_sr ha18
    rw [(run_genRand_eq_sr 32 tr_k).2] at ha20 hta10
    obtain ⟨_, ha21, ha22, hta11⟩ := run_bind_some_sr ha20
    rw [(run_guard_some_sr ha21).2] at ha22 hta11
    obtain ⟨_, ha23, ha24, hta12⟩ := run_bind_some_sr ha22
    rw [(run_guard_some_sr ha23).2] at ha24 hta12
    obtain ⟨_, ha25, ha26, hta13⟩ := run_bind_some_sr ha24
    rw [(run_genRand_eq_sr 32 _).2] at ha26 hta13
    rw [DY.Traceful.run_pure] at hta13
    exact hta9.trans (hta10.trans (hta11.trans (hta12.trans hta13)))
  rw [hah_tr] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
  rw [(run_genRand_eq_sr 32 _).2] at h4 htr2
  obtain ⟨_, h5, h6, htr3⟩ := run_bind_some_sr h4
  rw [(run_sendMessage_eq_sr _ _).2] at h6 htr3
  obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sr h6
  rw [(run_sendMessage_eq_sr _ _).2] at h8 htr4
  obtain ⟨_, h9, h10, htr5⟩ := run_bind_some_sr h8
  rw [(run_traceLength_eq_sr _).2] at h10 htr5
  obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sr h10
  rw [(run_logEvent_eq_sr _ _).2] at h12 htr6
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sr h12
  rw [(run_logEvent_eq_sr _ _).2] at h14 htr7
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sr h14
  rw [(run_logEvent_eq_sr _ _).2] at h16 htr8
  rw [(run_storeLocalState_eq_sr _ _ _).2] at htr8
  set trN' := (Step.aliceStart a b idStateIdx regIdxB h).next tr_k
  have htrN'_eq : trN' = (((((((((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
      (NetE o.ek)).append (NetE o.ct)).append (EvE _)).append
      (⟨_⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
      (⟨_⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).append
      (⟨⟨a, _⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) :=
    hnext_eq.trans (htr1.trans (htr2.trans (htr3.trans (htr4.trans
      (htr5.trans (htr6.trans (htr7.trans htr8)))))))
  have hlen_trN' : trN'.length = tr_k.length + 9 := by
    rw [htrN'_eq]; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hat_k : (trN'.at? tr_k.length : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    rw [htrN'_eq]
    repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
    exact at?_append_eq tr_k (RndE 32)
  have hat_k1 : (trN'.at? (tr_k.length + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    rw [htrN'_eq]
    repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
    exact at?_append_eq_of_proj (tr_k.append (RndE 32)) (RndE 32)
      (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
      (some (RndE 32)) (by rw [DY.TraceEntryHas.inj_proj_eq])
  have hat_k2 : (trN'.at? (tr_k.length + 2) : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    rw [htrN'_eq]
    repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
    exact at?_append_eq_of_proj ((tr_k.append (RndE 32)).append (RndE 32)) (RndE 32)
      (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
      (some (RndE 32)) (by rw [DY.TraceEntryHas.inj_proj_eq])
  have hat_none : ∀ d, 3 ≤ d → d < 9 → (trN'.at? (tr_k.length + d) : Option DY.Random.ExecEntryT) = none := by
    intro d hd1 hd2
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rw [htrN'_eq]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
      exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
    · repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
      exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
    · repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
      exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
    · repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
      exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
    · repeat (rw [at?_append_of_lt]; swap; (simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega))
      exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
    · exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (none : Option DY.Random.ExecEntryT) rfl
  have hnr : (newRandoms tr_k trN').map (·.1) =
      [randTerm tr_k.length 32, randTerm (tr_k.length + 1) 32, randTerm (tr_k.length + 2) 32] := by
    unfold newRandoms newIndices
    rw [hlen_trN', Nat.add_sub_cancel_left]
    have hr9 : List.range' tr_k.length 9 =
        [tr_k.length, tr_k.length + 1, tr_k.length + 2, tr_k.length + 3,
         tr_k.length + 4, tr_k.length + 5, tr_k.length + 6, tr_k.length + 7, tr_k.length + 8] := by
      simp [List.range']
    rw [hr9]
    simp [hat_k, hat_k1, hat_k2, hat_none 3 (by omega) (by omega),
      hat_none 4 (by omega) (by omega), hat_none 5 (by omega) (by omega),
      hat_none 6 (by omega) (by omega), hat_none 7 (by omega) (by omega),
      hat_none 8 (by omega) (by omega), RndE]
  have hv1 : rngEntry (randTerm tr_k.length 32) ∈
      stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false := by
    simp only [stepView, hok, ↓reduceIte]
    refine List.mem_append_left _ ?_
    unfold aliceVis
    rw [show (Step.aliceStart a b idStateIdx regIdxB h).next tr_k = trN' from rfl, hnr]
    simp only [aliceDraws, List.cons_append, List.mem_cons]
    exact Or.inr (Or.inl trivial)
  have hv2 : (⟨.rng, [randTerm (tr_k.length + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false := by
    simp only [stepView, hok, ↓reduceIte]
    refine List.mem_append_left _ ?_
    unfold aliceVis
    rw [show (Step.aliceStart a b idStateIdx regIdxB h).next tr_k = trN' from rfl, hnr]
    simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append]
    right; right; left
    unfold kyberCoinEntries
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
  exact ⟨hgwfN.1 _ (hvis_sub _ hv1) rfl tr_k.length 32 (by decide) (by simp [rngEntry]),
         hgwfN.1 _ (hvis_sub _ hv2) rfl (tr_k.length + 1) 32 (by decide) (by simp)⟩

private theorem baseAndSkippedInv_bobStart {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hreal : RealPrimsMatchKg cfg.interp)
    (hHyps : ProjHyps cfg)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN)
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr_k = true) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr_k) := by
  have hrl := projHyps_setup_rand_lens hHyps
  have hpqSt_mp : ∀ idx ls, tr_k.getLocalStateAt PQXDHState idx = some ls →
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 ls.state.sk := by
    intro idx ls hget
    rcases hr_k.pqSt_trN idx ls hget with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨hw, _, rfl⟩ | ⟨hw, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl (hrl.2.2.2.2.2.2.2.2.2.2 hw).1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 hw).2.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.2.2.2.2.1))
    · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.2.1))
  have hok' : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.Composed.bobStart.reachability
      (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold Step.next Step.toInput
  rw [stepIn_next_eq_sr DY.Libsignal.Composed.bobStart.reachability
    (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr_k]
  dsimp only [DY.Libsignal.Composed.bobStart.reachability]
  unfold bobStart at hrun ⊢
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some_sr hrun
  -- Analyze bobHandshake
  have hbh : MemoProjectsToPrefix cfg r0 trN tr0 vis0 o.keys.rk ∧
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 o.keys.pqr ∧
      MemoProjectsToPrefix cfg r0 trN tr0 vis0 o.spkSk ∧
      ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr_k).2.val = tr_k := by
    unfold bobHandshake at h1 ⊢
    obtain ⟨ikB, hb1, hb2, htb1⟩ := run_bind_some_sr h1
    obtain ⟨hikB_at, hikB_t⟩ := run_getKey_some_sr hb1; rw [hikB_t] at hb2 htb1
    obtain ⟨spkSk, hb3, hb4, htb2⟩ := run_bind_some_sr hb2
    obtain ⟨hspk_at, hspk_t⟩ := run_getKey_some_sr hb3; rw [hspk_t] at hb4 htb2
    obtain ⟨pqsk, hb5, hb6, htb3⟩ := run_bind_some_sr hb4
    obtain ⟨hpqsk_at, hpqsk_t⟩ := run_getKey_some_sr hb5; rw [hpqsk_t] at hb6 htb3
    obtain ⟨opkSk, hopk_mp, hb8, htb4⟩ : ∃ opkSk : Option DY.Bytes,
        (∀ s, opkSk = some s → MemoProjectsToPrefix cfg r0 trN tr0 vis0 s) ∧
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.Libsignal.PQXDH.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
          pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                  pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                  ek, ct, spkSk, keys } : DY.Libsignal.PQXDH.BobHandshakeOut)).run tr_k).1 = some o ∧
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr_k).2.val =
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.Libsignal.PQXDH.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
          pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                  pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                  ek, ct, spkSk, keys } : DY.Libsignal.PQXDH.BobHandshakeOut)).run tr_k).2.val := by
      have hpre_b : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr_k).2.val =
          ((do
            let opkSk ← match kh.opk with
              | some i => do pure (some (← getKey b i .oneTimePrekey))
              | none => pure none
            let (ikA, _) ← lookupIdentity a regIdxA
            let ek ← DY.Network.receiveMessage mh.ek
            let ct ← DY.Network.receiveMessage mh.ct
            guard (DY.Libsignal.PQXDH.isCanonicalKey ek)
            let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
            pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                    pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                    ek, ct, spkSk, keys } : DY.Libsignal.PQXDH.BobHandshakeOut)).run tr_k).2.val :=
        htb1.trans (htb2.trans htb3)
      cases hopk_kh : kh.opk with
      | none =>
        rw [hopk_kh] at hb6 hpre_b; dsimp only at hb6 hpre_b
        exact ⟨none, (fun _ h => by cases h), hb6, hpre_b⟩
      | some i =>
        rw [hopk_kh] at hb6 hpre_b; dsimp only at hb6 hpre_b
        obtain ⟨ov, ho1, ho2, hto⟩ := run_bind_some_sr hb6
        obtain ⟨hov_at, hov_t⟩ := run_getKey_some_sr ho1; rw [hov_t] at ho2 hto
        refine ⟨some ov, fun s hs => ?_, ho2, hpre_b.trans hto⟩
        injection hs with hs'; subst hs'
        exact hpqSt_mp i _ hov_at
    obtain ⟨⟨ikA, vkA⟩, hb9, hb10, htb5⟩ := run_bind_some_sr hb8
    obtain ⟨⟨hon, hikA_ev⟩, hikA_t⟩ := run_lookupIdentity_some_sr hb9; rw [hikA_t] at hb10 htb5
    have hmp_ikA : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ikA := by
      rcases hr_k.idReg_eq regIdxA a ikA vkA hon hikA_ev with
        ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
      · exact dhPk_memoProjects_of_sk hc (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.1)))
      · exact dhPk_memoProjects_of_sk hc (randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1)))
    obtain ⟨ek, hb11, hb12, htb6⟩ := run_bind_some_sr hb10
    obtain ⟨hek_net, hek_t⟩ := run_receiveMessage_some_sr hb11; rw [hek_t] at hb12 htb6
    obtain ⟨ct, hb13, hb14, htb7⟩ := run_bind_some_sr hb12
    obtain ⟨hct_net, hct_t⟩ := run_receiveMessage_some_sr hb13; rw [hct_t] at hb14 htb7
    obtain ⟨_, hb15, hb16, htb8⟩ := run_bind_some_sr hb14
    rw [(run_guard_some_sr hb15).2] at hb16 htb8
    cases hba : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
    | none => rw [hba, DY.Traceful.run_failure] at hb16; cases hb16
    | some keys =>
      rw [hba, DY.Traceful.run_pure] at hb16 htb8
      injection hb16 with ho_eq; subst ho_eq
      have hmp_ikB := hpqSt_mp kh.ik _ hikB_at
      have hmp_spk := hpqSt_mp kh.spk _ hspk_at
      have hmp_pqsk := hpqSt_mp kh.pqspk _ hpqsk_at
      have hmp_ek : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ek :=
        memoProjects_attackerKnows hc hleN hinv.1
          (DY.Trace.MessageSentAt_implies_AttackerKnows tr_k ek mh.ek
            ((DY.Trace.MessageSentAt_eq_getMessageSentAt ek mh.ek tr_k).mpr hek_net))
      have hmp_ct : MemoProjectsToPrefix cfg r0 trN tr0 vis0 ct :=
        memoProjects_attackerKnows hc hleN hinv.1
          (DY.Trace.MessageSentAt_implies_AttackerKnows tr_k ct mh.ct
            ((DY.Trace.MessageSentAt_eq_getMessageSentAt ct mh.ct tr_k).mpr hct_net))
      unfold bobAgreement at hba
      simp only [Option.pure_def, Option.some.injEq] at hba
      subst hba
      have hmp_ss : MemoProjectsToPrefix cfg r0 trN tr0 vis0
          ((errToOption (DY.PQKem.kemDecap pqsk ct)).getD (DY.PQKem.kemRejKey pqsk ct)) := by
        cases hdec : errToOption (DY.PQKem.kemDecap pqsk ct) with
        | none => exact kemRejKey_memoProjects hmp_pqsk hmp_ct
        | some ss => exact kemDecap_memoProjects hreal hmp_pqsk hmp_ct hdec
      have hmp_ikm := pqxdhIkm_memoProjects (dh4 := opkSk.map (agree ek ·))
        (agree_memoProjects hc hmp_ikA hmp_spk)
        (agree_memoProjects hc hmp_ek hmp_ikB)
        (agree_memoProjects hc hmp_ek hmp_spk)
        (fun d hd => by
          cases opkSk with
          | none => cases hd
          | some s =>
            cases hd
            exact agree_memoProjects hc hmp_ek (hopk_mp s rfl))
        hmp_ss
      have ⟨hrk, _, hpqr⟩ := pqxdhKdf_memoProjects hmp_ikm
      exact ⟨hrk, hpqr, hmp_spk,
        htb4.trans (htb5.trans (htb6.trans (htb7.trans htb8)))⟩
  rw [hbh.2.2.2] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some_sr h2
  obtain ⟨⟨raw, hraw_net, hraw_p⟩, hmsg_t⟩ := run_receiveSignalMsg_some_sr h3
  rw [hmsg_t] at h4 htr2
  have ⟨hmsg_rk, hmsg_pq⟩ := rawMsg_fields_memoProjects hc hleN hinv.1 hraw_net hraw_p
  obtain ⟨pending, h5, h6, htr3⟩ := run_bind_some_sr h4
  set st0 := initBobState a (DY.Libsignal.PQXDH.serializedIk o.ikB)
    (DY.Libsignal.PQXDH.serializedIk o.ikA) o.spkSk msg.ratchetKey o.keys.rk o.keys.ck o.keys.pqr
  have hdec := baseAndSkippedInv_decryptInMemory hc hinv
    hbh.1 hbh.2.2.1
    (spqrInit_memoProjects hbh.2.1 (literalToBytes_memoProjects _))
    (fun _ hc' => by cases hc')
    hmsg_rk hmsg_pq h5
  set tr1 := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr_k).2.val
  obtain ⟨tr2, hopk_inv, h8, htr4⟩ : ∃ tr2 : ExecTrace,
      BaseAndSkippedInv cfg r0 trN tr0 vis0 tr2 ∧
      ((do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
        pending.logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
        pending.commit b none).run tr2).1 = some retIdx ∧
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr_k).2.val =
      ((do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
        pending.logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
        pending.commit b none).run tr2).2.val := by
    have hpre_s := htr1.trans (htr2.trans htr3)
    cases ho : o.opk with
    | none =>
      rw [ho] at h6 hpre_s; dsimp only at h6 hpre_s
      exact ⟨tr1, hdec.1, h6, hpre_s⟩
    | some opk =>
      rw [ho] at h6 hpre_s; dsimp only at h6 hpre_s
      obtain ⟨_, hg1, hg2, htg1⟩ := run_bind_some_sr h6
      rw [(run_guardTrace_some_sr hg1).2] at hg2 htg1
      obtain ⟨_, hl1, hl2, htg2⟩ := run_bind_some_sr hg2
      rw [(run_logEvent_eq_sr _ tr1).2] at hl2 htg2
      exact ⟨tr1.append (⟨PQXDHEvent.OPKUsed b opk⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent),
        baseAndSkippedInv_append_pqEv _ hdec.1, hl2, hpre_s.trans (htg1.trans htg2)⟩
  obtain ⟨doneIdx, h9, h10, htr5⟩ := run_bind_some_sr h8
  rw [(run_traceLength_eq_sr tr2).2] at h10 htr5
  obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sr h10
  rw [(run_logEvent_eq_sr _ tr2).2] at h12 htr6
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sr h12
  have hlr_inv := baseAndSkippedInv_pendingLogRatchet pending b
    (baseAndSkippedInv_append_pqEv (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) hopk_inv)
  set tr3 := ((pending.logRatchet b).run _).2.val
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sr h14
  rw [(run_logEvent_eq_sr _ tr3).2] at h16 htr8
  unfold bobStart at htr4
  rw [htr4, htr5, htr6, htr7, htr8]
  exact baseAndSkippedInv_pendingCommit pending b none
    (baseAndSkippedInv_append_cEv _ hlr_inv) hdec.2

private theorem baseAndSkippedInv_messageEncrypt {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k)
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr_next : TraceRel cfg ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k)
      ((projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0_k))
    (hleN_next : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k ≤ trN)
    (hle0_next : (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr_k = true)
    (hsend_mem : ∀ msg, lastSent tr_k ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k) = some msg →
      projTerm cfg msg ∈ prefixTerms r0 tr0 vis0) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k) := by
  have hleN : tr_k ≤ trN := DY.Trace.le_trans _ _ _ (step_le_next _ _) hleN_next
  have hle0 : tr0_k ≤ tr0 := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle0_next
  have hok' : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr_k).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq_sr DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr_k
  rw [hnext_eq] at hr_next hleN_next hsend_mem ⊢
  unfold messageEncrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some_sr h1; rw [hst_t] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
  rw [(run_guard_some_sr h3).2] at h4 htr2
  obtain ⟨m, h5, h6, htr3⟩ := run_bind_some_sr h4
  have ⟨hm1, hm2⟩ := run_genRand_eq_sr 32 tr_k
  rw [hm1] at h5; injection h5 with hm_eq; subst hm_eq
  rw [hm2] at h6 htr3
  obtain ⟨coins, h7, h8, htr4⟩ := run_bind_some_sr h6
  have ⟨hc1, hc2⟩ := run_genRand_eq_sr coinsLen (tr_k.append (RndE 32))
  rw [hc1] at h7; injection h7 with hc_eq; subst hc_eq
  rw [hc2] at h8 htr4
  set tr2 := (tr_k.append (RndE 32)).append (RndE coinsLen)
  set coinsT := randTerm (tr_k.append (RndE 32)).length coinsLen
  set spqrOut := DY.Spqr.spqrSend st.spqr coinsT
  have hspqr_eta : spqrOut = (spqrOut.1, spqrOut.2.1, spqrOut.2.2) := rfl
  rw [hspqr_eta] at h8 htr4; dsimp only at h8 htr4
  obtain ⟨_, h9, h10, htr5⟩ := run_bind_some_sr h8
  rw [(run_sendMessage_eq_sr spqrOut.2.1 tr2).2] at h10 htr5
  set tr3 := tr2.append (NetE spqrOut.2.1)
  have hkdf_eta : kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) := rfl
  rw [hkdf_eta] at h10 htr5; dsimp only at h10 htr5
  obtain ⟨pqSalt, h11, h12, htr6⟩ := run_bind_some_sr h10
  obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some_sr h11; rw [hpq_t] at h12 htr6
  set ck' := (kdfCk st.cks).1
  set seed := (kdfCk st.cks).2
  set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr_k.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sr h12
  rw [(run_logEvent_eq_sr _ tr3).2] at h14 htr7
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sr h14
  unfold logMessageKeyAndStore at h15 h16 htr8
  obtain ⟨_, hm1', hm2', htrm⟩ := run_bind_some_sr h15
  rw [(run_logEvent_eq_sr _ _).2] at hm2' htrm
  rw [(run_storeLocalState_eq_sr _ _ _).2] at htrm
  rw [htrm] at h16 htr8
  rw [(run_sendMessage_eq_sr (DY.Concat.concat wire mac) _).2] at htr8
  set tr_st := ((tr3.append (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
      (randTerm tr_k.length 32)⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
    (⟨TREvent.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx⟩ :
      DY.ProtocolEvent.ExecEntryT TREvent))
  have htr_final : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr_k).2.val =
      (tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac)) :=
    htr1.trans (htr2.trans (htr3.trans (htr4.trans (htr5.trans (htr6.trans (htr7.trans htr8))))))
  rw [htr_final] at hr_next hleN_next hsend_mem ⊢
  -- 1. MemoProjectsToPrefix for st.spqr (from st stored on tr_k)
  have hmp_spqr : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st.spqr :=
    stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at
      (by simp [trStateFields])
  -- 2. MemoProjectsToPrefix for coinsT (from st'.spqr stored on tr_next, since fillAllowed_rand is True!)
  have hFill_k : ∀ u, u.AttackerKnows tr_k → MemoProjectsToPrefix cfg r0 trN tr0 vis0 u :=
    fun u hu => memoProjects_attackerKnows hc hleN hinv.1 hu
  have hst'_at : DY.ExecTrace.getLocalStateAt TRState
      ((tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac)))
      tr_st.length = some ⟨me, st'⟩ := by
    unfold DY.ExecTrace.getLocalStateAt
    rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        at?_append_eq]
    rfl
  have hcoins_ge : baseTotal cfg.w.withOpk ≤ (tr_k.append (RndE 32)).length := by
    have := hr_k.base_le
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  have hmp_coins : MemoProjectsToPrefix cfg r0 trN tr0 vis0 coinsT := by
    refine memoProjects_of_projMemo hc hHyps hleN hFill_k coinsT ?_
      (safeTerm_randTerm_ge cfg hcoins_ge)
      (by dsimp only [coinsT, randTerm]; rw [termDepth_rand]; exact hHyps.hM)
      (by change FillAllowed cfg _ ({ timestamp := _, size := _ } : DY.Random.Random DY.Bytes).pack; rw [fillAllowed_rand]; trivial)
    intro y hy _ _
    have hser_mem := stored_trState_in_prefixTerms (vis0 := vis0) hNe0 hsetup0 hr_next hle0_next hst'_at
    refine List.mem_flatMap.mpr ⟨_, hser_mem, ?_⟩
    refine serialize_localTR_field_memo_sub cfg.interp' cfg.S0 (projGhost cfg)
      { participant := me, state := projTRState cfg st' } (f := projTerm cfg spqrOut.1)
      (by simp [trStateFields, projTRState, st']) y ?_
    change y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg spqrOut.1)).memo
    have hsp1 : spqrOut.1 = ({ st := st.spqr, coins := coinsT } : DY.Spqr.SendState.SubF DY.Bytes).pack := rfl
    rw [hsp1, projTerm_spqrSendSt, gamma'_spqrSendSt_eq]
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact Or.inr hy
  have hmp_key : MemoProjectsToPrefix cfg r0 trN tr0 vis0 spqrOut.2.1 :=
    spqrSend_key_memoProjects hmp_spqr hmp_coins
  -- 3. MemoProjectsToPrefix for concat wire mac (using hsend_mem + FillAllowed on tr_k)
  have hst_safe := hr_k.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have hFill_m : FillAllowed cfg (·.AttackerKnows tr_k) (randTerm tr_k.length 32) := by
    change FillAllowed cfg _ ({ timestamp := _, size := _ } : DY.Random.Random DY.Bytes).pack
    rw [fillAllowed_rand]; trivial
  have hFill_coins : FillAllowed cfg (·.AttackerKnows tr_k) coinsT := by
    change FillAllowed cfg _ ({ timestamp := _, size := _ } : DY.Random.Random DY.Bytes).pack
    rw [fillAllowed_rand]; trivial
  have hFill_spqr := fillAllowed_spqrSend cfg (·.AttackerKnows tr_k) hst_safe.2.2.2.2.2.2.1.2.2.1 hFill_coins
  have hFill_pqSalt : FillAllowed cfg (·.AttackerKnows tr_k) pqSalt := by
    rw [DY.Trace.getMessageSentAt_eq_1] at hpq_net
    cases hat1 : (tr3.at? pqIdx : Option DY.Network.ExecEntryT) with
    | none => rw [hat1] at hpq_net; cases hpq_net
    | some e1 =>
      rw [hat1] at hpq_net; injection hpq_net with hpq_eq; subst hpq_eq
      rcases at?_append_cases hat1 with ⟨_, htr2⟩ | ⟨_, hproj1⟩
      · rcases at?_append_cases htr2 with ⟨_, htr1⟩ | ⟨_, hproj2⟩
        · rcases at?_append_cases htr1 with ⟨_, htr0'⟩ | ⟨_, hproj3⟩
          · exact (traceRel_getMessageSentAt_inv hr_k (by rw [DY.Trace.getMessageSentAt_eq_1, htr0'])).2.2.1
          · rw [show (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE 32) : ExecTrace.Entry) :
                Option DY.Network.ExecEntryT) = none from rfl] at hproj3
            cases hproj3
        · rw [show (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE coinsLen) : ExecTrace.Entry) :
              Option DY.Network.ExecEntryT) = none from rfl] at hproj2
          cases hproj2
      · have h_eq : (some (NetE spqrOut.2.1) : Option DY.Network.ExecEntryT) = some e1 := hproj1
        have he1 : e1 = NetE spqrOut.2.1 := (Option.some.inj h_eq).symm
        subst he1; exact hFill_spqr.2.1
  have hFill_seed : FillAllowed cfg (·.AttackerKnows tr_k) seed :=
    (fillAllowed_kdfCk cfg _ hst_safe.2.2.2.2.1.2.2.1).2
  have hFill_keys := fillAllowed_trMsgKeys cfg _ hFill_pqSalt hFill_seed
  have hFill_wire : FillAllowed cfg (·.AttackerKnows tr_k) wire := by
    change FillAllowed cfg (·.AttackerKnows tr_k)
      ({ version := DY.Libsignal.TripleRatchet.messageVersion,
         senderRatchetKey := DY.DiffieHellman.dhPk st.dhs,
         counter := st.ns, previousCounter := st.pn,
         ciphertext := DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr_k.length 32),
         pqRatchet := spqrOut.2.2,
         encodingVariation := DY.TrWire.canonicalVariation } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
    rw [fillAllowed_trWire]; dsimp only
    refine ⟨?_, ?_, hFill_spqr.2.2⟩
    · exact (fillAllowed_dhPk cfg _ st.dhs).mpr hst_safe.2.2.2.1.2.2.1
    · exact (fillAllowed_sym cfg _ keys.cipherKey keys.iv (randTerm tr_k.length 32)).mpr
        ⟨hFill_keys.1, hFill_keys.2.2, hFill_m⟩
  have hFill_mac : FillAllowed cfg (·.AttackerKnows tr_k) mac :=
    fillAllowed_computeMac cfg _ hFill_keys.2.1 hst_safe.1.2.2.1 hst_safe.2.1.2.2.1 hFill_wire
  have hFill_msg : FillAllowed cfg (·.AttackerKnows tr_k) (DY.Concat.concat wire mac) :=
    (fillAllowed_concat cfg _ wire mac).mpr ⟨hFill_wire, hFill_mac⟩
  have hlast_eq : lastSent tr_k
      ((tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac))) =
      some (DY.Concat.concat wire mac) := by
    unfold lastSent
    have hlt : tr_k.length < ((tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac))).length := by
      simp [tr_st, tr3, tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    simp only [hlt, ↓reduceIte]
    rw [DY.Trace.getMessageSentAt_eq_1]
    have hsub : ((tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac))).length - 1 =
        (tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))).length := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hsub, at?_append_eq]
  have hmsg_at : ((tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))).append (NetE (DY.Concat.concat wire mac))).getMessageSentAt
      (tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).length = some (DY.Concat.concat wire mac) := by
    rw [DY.Trace.getMessageSentAt_eq_1, at?_append_eq]
  have hmsg_inv := traceRel_getMessageSentAt_inv hr_next hmsg_at
  have hmsg_dep : termDepth (DY.Concat.concat wire mac) ≤ cfg.M := by
    have hmsg_trN : trN.getMessageSentAt
        (tr_st.append (⟨⟨me, st'⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))).length = some (DY.Concat.concat wire mac) := by
      rw [DY.Trace.getMessageSentAt_eq_1] at hmsg_at ⊢
      rw [at?_of_le_sr hleN_next (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hmsg_at
    exact hDepth.1 _ _ hmsg_trN
  have hmp_msg : MemoProjectsToPrefix cfg r0 trN tr0 vis0 (DY.Concat.concat wire mac) := by
    refine memoProjects_of_projMemo hc hHyps hleN hFill_k _ ?_ hmsg_inv.1 hmsg_dep hFill_msg
    intro y hy _ _
    exact List.mem_flatMap.mpr ⟨_, hsend_mem _ hlast_eq, hy⟩
  exact baseAndSkippedInv_append_net
    (baseAndSkippedInv_append_trSt _ _
      (baseAndSkippedInv_append_trEv
        (baseAndSkippedInv_append_trEv
          (baseAndSkippedInv_append_net
            (baseAndSkippedInv_append_rnd coinsLen
              (baseAndSkippedInv_append_rnd 32 hinv))
            hmp_key)
          (fun _ _ _ _ _ _ hc => by cases hc))
        (fun _ _ _ _ _ _ hc => by cases hc)))
    hmp_msg

private theorem baseAndSkippedInv_messageDecrypt {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr_k = true) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr_k) := by
  have hok' : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold Step.next Step.toInput
  rw [stepIn_next_eq_sr DY.Libsignal.TripleRatchet.messageDecrypt.reachability
    (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr_k]
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability]
  unfold messageDecrypt at hrun ⊢
  obtain ⟨st0, h1, h2, htr1⟩ := run_bind_some_sr hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some_sr h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some_sr h2
  obtain ⟨⟨raw, hraw_net, hraw_p⟩, hmsg_t⟩ := run_receiveSignalMsg_some_sr h3
  rw [hmsg_t] at h4 htr2
  have ⟨hmsg_rk, hmsg_pq⟩ := rawMsg_fields_memoProjects hc hleN hinv.1 hraw_net hraw_p
  obtain ⟨pending, h5, h6, htr3⟩ := run_bind_some_sr h4
  have hst_f : ∀ {f}, f ∈ trStateFields st0 → MemoProjectsToPrefix cfg r0 trN tr0 vis0 f :=
    fun hf => stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at hf
  have hdec := baseAndSkippedInv_decryptInMemory hc hinv
    (hst_f (by simp [trStateFields]))
    (hst_f (by simp [trStateFields]))
    (hst_f (by simp [trStateFields]))
    (fun c hc' => hst_f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc', by simp⟩)))
    hmsg_rk hmsg_pq h5
  obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sr h6
  rw [htr1, htr2, htr3, htr4]
  exact baseAndSkippedInv_pendingCommit pending me (some stateIdx)
    (baseAndSkippedInv_pendingLogRatchet pending me hdec.1) hdec.2

private theorem baseAndSkippedInv_messageDecryptSkipped {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr_k = true) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0
      ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr_k) := by
  have hok' : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold Step.next Step.toInput
  rw [stepIn_next_eq_sr DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
    (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr_k]
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability]
  unfold messageDecryptSkipped at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some_sr h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some_sr h2
  obtain ⟨⟨raw, hraw_net, hraw_p⟩, hmsg_t⟩ := run_receiveSignalMsg_some_sr h3
  rw [hmsg_t] at h4 htr2
  have ⟨_, hmsg_pq⟩ := rawMsg_fields_memoProjects hc hleN hinv.1 hraw_net hraw_p
  obtain ⟨e, h5, h6, htr3⟩ := run_bind_some_sr h4
  have hge_t : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr_k).2.val = tr_k := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_t] at h6 htr3
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h6 htr3; dsimp only at h6 htr3
    obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sr h6
    rw [(run_guard_some_sr h7).2] at h8 htr4
    obtain ⟨_, h9, h10, htr5⟩ := run_bind_some_sr h8
    rw [(run_guardTrace_some_sr h9).2] at h10 htr5
    cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hsp, DY.Traceful.run_failure] at h10; cases h10
    | some sk =>
      rw [hsp] at h10 htr5; dsimp only at h10 htr5
      obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sr h10
      rw [(run_sendMessage_eq_sr sk.2 tr_k).2] at h12 htr6
      obtain ⟨pqSalt, h13, h14, htr7⟩ := run_bind_some_sr h12
      rw [(run_receiveMessage_some_sr h13).2] at h14 htr7
      obtain ⟨m, h15, h16, htr8⟩ := run_bind_some_sr h14
      have htr_vm : ((verifyMacAndDecrypt st msg pqSalt seed).run (tr_k.append (NetE sk.2))).2.val =
          tr_k.append (NetE sk.2) := by
        unfold verifyMacAndDecrypt at h15 ⊢
        obtain ⟨_, hv1, hv2, htrv⟩ := run_bind_some_sr h15
        rw [(run_guard_some_sr hv1).2] at hv2 htrv
        rw [htrv]
        simp [liftM, monadLift, MonadLift.monadLift, DY.Traceful.run_mk]
      rw [htr_vm] at h16 htr8
      obtain ⟨_, h17, h18, htr9⟩ := run_bind_some_sr h16
      rw [(run_logEvent_eq_sr _ _).2] at h18 htr9
      obtain ⟨_, h19, h20, htr10⟩ := run_bind_some_sr h18
      rw [(run_logEvent_eq_sr _ _).2] at h20 htr10
      unfold logMessageKeyAndStore at h20 htr10
      obtain ⟨_, hm1, hm2, htrm⟩ := run_bind_some_sr h20
      rw [(run_logEvent_eq_sr _ _).2] at hm2 htrm
      rw [(run_storeLocalState_eq_sr _ _ _).2] at htrm
      have htr_fin : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr_k).2.val =
          ((((tr_k.append (NetE sk.2)).append (⟨TREvent.SkippedKeyUsed s skIdx⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
            (⟨TREvent.Received me st.peer pk n m⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
            (⟨TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx⟩ :
              DY.ProtocolEvent.ExecEntryT TREvent)).append
            (⟨⟨me, { st with spqr := sk.1 }⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
              (DY.PersistentLocalState.LocalState TRState)) := by
        unfold messageDecryptSkipped
        rw [htr1, htr2, htr3]
        exact htr4.trans (by rw [hsp]; exact htr5.trans (htr6.trans
          (htr7.trans (htr8.trans (htr9.trans (htr10.trans htrm))))))
      rw [htr_fin]
      have hmp_spqr : MemoProjectsToPrefix cfg r0 trN tr0 vis0 st.spqr :=
        stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hr_k hleN hle0
          hDepth hinv.1 hst_at (by simp [trStateFields])
      exact baseAndSkippedInv_append_trSt _ _
        (baseAndSkippedInv_append_trEv
          (baseAndSkippedInv_append_trEv
            (baseAndSkippedInv_append_trEv
              (baseAndSkippedInv_append_net hinv (spqrRecv_key_memoProjects hsp hmp_spqr hmsg_pq))
              (fun _ _ _ _ _ _ hc => by cases hc))
            (fun _ _ _ _ _ _ hc => by cases hc))
          (fun _ _ _ _ _ _ hc => by cases hc))
  | _ => rw [hev, DY.Traceful.run_failure] at h6; cases h6

private theorem baseAndSkippedInv_expose {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    (hinv : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k)
    {s : Step} (hs : (∃ me idx k, s = .exposeKey me idx k) ∨
      (∃ me idx, s = .exposeSpqr me idx) ∨ (∃ skIdx, s = .exposeSkipped skIdx))
    (hok : s.ok tr_k = true) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (s.next tr_k) := by
  rcases hs with ⟨me, idx, k, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨skIdx, rfl⟩
  · have hok' : ((exposeKey me idx k).run tr_k).1.isSome = true := by
      unfold Step.ok Step.toInput at hok
      rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr_k] at hok
    obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok'
    unfold Step.next Step.toInput
    rw [stepIn_next_eq_sr DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr_k]
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]
    unfold exposeKey at hrun ⊢
    obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr hrun
    obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some_sr h1; rw [hst_t] at h2 htr1
    have hst_f : ∀ {f}, f ∈ trStateFields st → MemoProjectsToPrefix cfg r0 trN tr0 vis0 f :=
      fun hf => stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at hf
    cases k with
    | rk =>
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
      rw [(run_logEvent_eq_sr _ _).2] at h4 htr2
      rw [(run_sendMessage_eq_sr _ _).2] at htr2
      rw [htr1, htr2]
      exact baseAndSkippedInv_append_net
        (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
        (hst_f (by simp [trStateFields]))
    | dhs =>
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
      rw [(run_logEvent_eq_sr _ _).2] at h4 htr2
      rw [(run_sendMessage_eq_sr _ _).2] at htr2
      rw [htr1, htr2]
      exact baseAndSkippedInv_append_net
        (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
        (hst_f (by simp [trStateFields]))
    | cks =>
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
      rw [(run_logEvent_eq_sr _ _).2] at h4 htr2
      rw [(run_sendMessage_eq_sr _ _).2] at htr2
      rw [htr1, htr2]
      exact baseAndSkippedInv_append_net
        (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
        (hst_f (by simp [trStateFields]))
    | ckr pk =>
      dsimp only at h2 htr1
      cases hf : findRecvChain st.recv pk with
      | none => rw [hf, DY.Traceful.run_failure] at h2; cases h2
      | some c =>
        rw [hf] at h2 htr1; dsimp only at h2 htr1
        obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
        rw [(run_logEvent_eq_sr _ _).2] at h4 htr2
        rw [(run_sendMessage_eq_sr _ _).2] at htr2
        rw [htr1, htr2]
        exact baseAndSkippedInv_append_net
          (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
          (hst_f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_find?_eq_some hf, by simp⟩)))
  · have hok' : ((exposeSpqr me idx).run tr_k).1.isSome = true := by
      unfold Step.ok Step.toInput at hok
      rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr_k] at hok
    obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok'
    unfold Step.next Step.toInput
    rw [stepIn_next_eq_sr DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr_k]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability]
    unfold exposeSpqr at hrun ⊢
    obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr hrun
    obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some_sr h1; rw [hst_t] at h2 htr1
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
    rw [(run_logEvent_eq_sr _ _).2] at h4 htr2
    rw [(run_sendMessage_eq_sr _ _).2] at htr2
    rw [htr1, htr2]
    exact baseAndSkippedInv_append_net
      (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
      (stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at
        (by simp [trStateFields]))
  · have hok' : ((exposeSkipped skIdx).run tr_k).1.isSome = true := by
      unfold Step.ok Step.toInput at hok
      rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr_k] at hok
    obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok'
    unfold Step.next Step.toInput
    rw [stepIn_next_eq_sr DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr_k]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]
    unfold exposeSkipped at hrun ⊢
    obtain ⟨e, h1, h2, htr1⟩ := run_bind_some_sr hrun
    have hge : (DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr_k =
        ((tr_k.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)), ⟨tr_k, DY.Trace.le_refl tr_k⟩) := by
      rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge] at h1 h2 htr1; dsimp only at h1 h2 htr1
    cases hev : e.ev with
    | SkippedKeyStored s pk n seed rIdx srcIdx =>
      rw [hev] at h2 htr1; dsimp only at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
      rw [(run_guardTrace_some_sr h3).2] at h4 htr2
      obtain ⟨_, h5, h6, htr3⟩ := run_bind_some_sr h4
      rw [(run_logEvent_eq_sr _ _).2] at h6 htr3
      rw [(run_sendMessage_eq_sr _ _).2] at htr3
      rw [htr1, htr2, htr3]
      have hsk_at : tr_k.getEventAt TREvent skIdx = some (.SkippedKeyStored s pk n seed rIdx srcIdx) := by
        rw [DY.Trace.getEventAt_eq_1, h1]; dsimp only; rw [hev]
      exact baseAndSkippedInv_append_net
        (baseAndSkippedInv_append_trEv hinv (fun _ _ _ _ _ _ hc => by cases hc))
        (hinv.2 skIdx s pk n seed rIdx srcIdx hsk_at)
    | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

private theorem baseAndSkippedInv_invisible {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k tr0_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp)
    {pre : List Step}
    (hinv_step : ∀ x ∈ pre, x.cls = .invisible)
    (hwf : StepsWF pre tr_k)
    (hr_k : TraceRel cfg tr_k tr0_k)
    (hleN : runSteps pre tr_k ≤ trN)
    (hDepth : TraceDepthLe cfg.M trN)
    (hbi : BaseAndSkippedInv cfg r0 trN tr0 vis0 tr_k) :
    BaseAndSkippedInv cfg r0 trN tr0 vis0 (runSteps pre tr_k) ∧
    TraceRel cfg (runSteps pre tr_k) (runSteps (pre.map (projStep cfg)) tr0_k) := by
  induction pre generalizing tr_k tr0_k with
  | nil => exact ⟨hbi, hr_k⟩
  | cons s ss ih =>
    obtain ⟨hpre, _, hwf_rest⟩ := hwf
    have hcls : s.cls = .invisible := hinv_step s (by simp)
    cases s with
    | network msg =>
      have hle_next : (Step.network msg).next tr_k ≤ trN :=
        DY.Trace.le_trans _ _ _ (runSteps_le ss _) hleN
      have hle_k : tr_k ≤ trN := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_next
      have hd_next : TraceDepthLe cfg.M ((Step.network msg).next tr_k) :=
        traceDepthLe_of_le hle_next hDepth
      obtain ⟨_, _, _, hr1⟩ := sim_network hr_k hpre hd_next
      rw [step_network_preCond] at hpre
      have hbi1 : BaseAndSkippedInv cfg r0 trN tr0 vis0 ((Step.network msg).next tr_k) := by
        rw [step_network_next]
        exact baseAndSkippedInv_append_net hbi (memoProjects_attackerKnows hc hle_k hbi.1 hpre)
      exact ih (fun x hx => hinv_step x (by right; exact hx)) hwf_rest hr1 hleN hbi1
    | _ => cases hcls

private theorem stepsWF_append_sr {ss1 ss2 : List Step} {tr : ExecTrace} :
    StepsWF (ss1 ++ ss2) tr ↔ StepsWF ss1 tr ∧ StepsWF ss2 (runSteps ss1 tr) := by
  induction ss1 generalizing tr with
  | nil => simp [StepsWF, runSteps]
  | cons s ss ih => simp only [List.cons_append, StepsWF, runSteps, ih, and_assoc]

private theorem encSendEntry_msg_mem {tr tr' : ExecTrace} {stateIdx : Nat} {wrapped : Bool} {msg : DY.Bytes}
    (hlast : lastSent tr tr' = some msg)
    {u : VisEntry} (hu : u ∈ encSendEntry tr tr' stateIdx wrapped) :
    u.kind = .send ∧ msg ∈ u.terms := by
  unfold encSendEntry at hu
  rw [hlast] at hu; dsimp only at hu
  cases wrapped with
  | false =>
    cases hpend : pendingPreKey tr stateIdx with
    | none =>
      rw [hpend] at hu; simp only [List.mem_singleton] at hu
      subst hu; exact ⟨rfl, by simp⟩
    | some p =>
      rw [hpend] at hu; cases hu
  | true =>
    cases hpend : pendingPreKey tr stateIdx with
    | none =>
      rw [hpend] at hu; cases hu
    | some p =>
      rw [hpend] at hu; simp only [List.mem_singleton] at hu
      subst hu; exact ⟨rfl, by simp⟩

private theorem exposures_kind_leak {tr tr' : ExecTrace} {u : VisEntry}
    (hu : u ∈ exposures tr tr') : u.kind = .leak := by
  unfold exposures at hu
  rcases List.mem_append.mp hu with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h1
    unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    cases hget : tr'.getEventAt PQXDHEvent j with
    | none => rw [hget] at hj; cases hj
    | some ev =>
      rw [hget] at hj
      cases ev <;> simp at hj <;> (try (subst hj; rfl))
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h2
    unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    cases hget : tr'.getEventAt TREvent j with
    | none => rw [hget] at hj; cases hj
    | some ev =>
      rw [hget] at hj
      cases ev <;> simp at hj <;> (try (subst hj; rfl))

private theorem messageEncrypt_pt_term {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    {tr : ExecTrace} (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    ∀ u ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr true ++
           stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr false,
      u.kind = .pt → u.terms = [randTerm tr.length 32] := by
  have hok' : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sr DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr] at hok
  obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq_sr DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr
  -- Extract that tr.length has RndE 32
  unfold messageEncrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_sr hrun
  rw [(run_getLocalState_some_sr h1).2] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some_sr h2
  rw [(run_guard_some_sr h3).2] at h4 htr2
  obtain ⟨m, h5, h6, htr3⟩ := run_bind_some_sr h4
  have ⟨hm1, hm2⟩ := run_genRand_eq_sr 32 tr
  rw [hm1] at h5; injection h5 with hm_eq; rcases hm_eq with rfl
  rw [hm2] at h6 htr3
  have hle_m : tr.append (RndE 32) ≤ (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr := by
    rw [hnext_eq]; unfold messageEncrypt; rw [htr1, htr2, htr3]
    exact ((do
      let coins ← DY.Random.genRand coinsLen
      let (spqr', key, pqMsg) := DY.Spqr.spqrSend st.spqr coins
      let _ ← DY.Network.sendMessage key
      let (ck', seed) := kdfCk st.cks
      let pqSalt ← DY.Network.receiveMessage pqIdx
      let keys := trMsgKeys pqSalt seed
      let wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr.length 32)) pqMsg
      let mac := computeMac keys.macKey st.myIk st.peerIk wire
      DY.ProtocolEvent.logEvent (TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32))
      let _ ← logMessageKeyAndStore me (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx
        { st with cks := ck', ns := st.ns + 1, spqr := spqr' }
      DY.Network.sendMessage (DY.Concat.concat wire mac)).run (tr.append (RndE 32))).2.property
  have hlen_gt : tr.length < ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).length := by
    have := DY.Trace.length_le _ _ hle_m
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at this; omega
  have hat_tr : (((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).at? tr.length :
      Option DY.Random.ExecEntryT) = some (RndE 32) := by
    rw [at?_of_le_sr hle_m (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
    exact at?_append_eq tr (RndE 32)
  have hnr_head : ∃ rest, newRandoms tr ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr) =
      (randTerm tr.length 32, 32) :: rest := by
    unfold newRandoms newIndices
    have hdiff : ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).length - tr.length =
        (((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).length - tr.length - 1) + 1 := by omega
    rw [hdiff, List.range'_succ, List.filterMap_cons, hat_tr]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hnr⟩ := hnr_head
  intro u hu hpt
  have hchk : ∀ w : Bool, u ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr w →
      u.terms = [randTerm tr.length 32] := by
    intro w huw
    simp only [stepView, hok, ↓reduceIte, hnr, encDraws] at huw
    rcases List.mem_append.mp huw with hmain | hexp
    · rcases List.mem_append.mp hmain with hdraws | hsend
      · rcases List.mem_cons.mp hdraws with rfl | hrest
        · rfl
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrest
          simp [rngEntry] at hpt
      · unfold encSendEntry at hsend
        cases hlast : lastSent tr ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr) with
        | none => rw [hlast] at hsend; cases hsend
        | some msg =>
          have := (encSendEntry_msg_mem hlast hsend).1
          rw [this] at hpt; cases hpt
    · have := exposures_kind_leak hexp; rw [this] at hpt; cases hpt
  rcases List.mem_append.mp hu with h1 | h2
  · exact hchk true h1
  · exact hchk false h2

private theorem baseAndSkippedInv_of_matchesEventsAtKeygen {cfg : ProjCfg}
    (hc : ExternContractsHoldKeygen cfg.interp) (hreal : RealPrimsMatchKg cfg.interp)
    (hHyps : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    {trN tr0 : ExecTrace} {visN : List VisEntry}
    (hsetup0 : setupTrace (compRecordsReal cfg.interp' cfg.w) ≤ tr0)
    (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN)
    (hDepth : TraceDepthLe cfg.M trN)
    (hVisDep : ∀ v ∈ visN, (∀ t ∈ v.terms, termDepth t ≤ cfg.M) ∧
      ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ cfg.M)
    {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr_k : ExecTrace} {ss_rem : List Step} {evs_rem : List CliEventKg} {vis_rem : List VisEntry}
    (hm : MatchesEventsAtKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN idsKg bobBk tr_k ss_rem evs_rem vis_rem) :
    ∀ {tr0_k : ExecTrace} {ids0 : Option BundlePreKeyIds} {evs0_rem : List CliEvent},
      TraceRel cfg tr_k tr0_k →
      StepsWF ss_rem tr_k →
      runSteps ss_rem tr_k ≤ trN →
      runSteps (ss_rem.map (projStep cfg)) tr0_k ≤ tr0 →
      (∀ u ∈ vis_rem, u ∈ visN) →
      checkEventsCompatAt cfg.ks cfg.w idsKg ids0 evs_rem evs0_rem = true →
      BaseAndSkippedInv cfg (compRecordsReal cfg.interp' cfg.w) trN tr0
        (visN.map (projVisEntry cfg)) tr_k →
      BaseAndSkippedInv cfg (compRecordsReal cfg.interp' cfg.w) trN tr0
        (visN.map (projVisEntry cfg)) (runSteps ss_rem tr_k) ∧
      (∀ v ∈ vis_rem, v.kind = .pt →
        ∀ t ∈ v.terms, ∃ ts, t = randTerm ts 32 ∧ baseTotal cfg.w.withOpk ≤ ts) ∧
      (∀ v ∈ vis_rem, ∀ t ∈ v.terms, TermSafe cfg trN tr0 t) := by
  let r0 := compRecordsReal cfg.interp' cfg.w
  have hNe0 : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  induction hm with
  | nil hss =>
    rename_i idsKg' bobBk' tr_k' ss'
    intro tr0_k ids0 evs0_rem hr_k hwf hleN _ _ hcompat hbi
    cases evs0_rem with
    | cons _ _ => simp [checkEventsCompatAt] at hcompat
    | nil =>
      obtain ⟨hbi_end, _⟩ := baseAndSkippedInv_invisible hc hss hwf hr_k hleN hDepth hbi
      exact ⟨hbi_end, fun _ hv => (by cases hv), fun _ hv => (by cases hv)⟩
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' evKg evsKg' v vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    cases evs0_rem with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0 rest0 =>
      cases e0 with
      | env _ => simp [checkEventsCompatAt] at hcompat
      | run ev0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat
        obtain ⟨hrun_c, hrest_c⟩ := hcompat
        obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := stepsWF_append_sr.mp hwf
        rw [runSteps_append, runSteps] at hleN
        rw [List.map_append, List.map_cons, runSteps_append, runSteps] at hle0
        have hleN_next : s.next (runSteps pre tr_k') ≤ trN :=
          DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN
        have hleN_pre : runSteps pre tr_k' ≤ trN :=
          DY.Trace.le_trans _ _ _ (step_le_next s _) hleN_next
        have hle0_next : (projStep cfg s).next (runSteps (pre.map (projStep cfg)) tr0_k) ≤ tr0 :=
          DY.Trace.le_trans _ _ _ (runSteps_le (ss'.map (projStep cfg)) _) hle0
        have hle0_pre : runSteps (pre.map (projStep cfg)) tr0_k ≤ tr0 :=
          DY.Trace.le_trans _ _ _ (step_le_next (projStep cfg s) _) hle0_next
        obtain ⟨hbi_pre, hr_pre⟩ := baseAndSkippedInv_invisible hc hpre hwf_pre hr_k hleN_pre hDepth hbi
        have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre tr_k')) :=
          traceDepthLe_of_le hleN_next hDepth
        have hv_sub : ∀ u ∈ v, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_left _ hu)
        have hvs_sub : ∀ u ∈ vs, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_right _ hu)
        obtain ⟨_, _, _, hr_next, _, _, _⟩ :=
          runMatches_proj hHyps hM4 hA hB hregA hr_pre hpre_s hloc_s hd_next
            (fun u hu => hVisDep u (hv_sub u hu)) hrun hrun_c
        obtain ⟨hcls, _, hfits, _, hok, hexit, hvis_eq, inp, drs, outs, hv_eq, hbme_inp, hdrs, houts, _, _⟩ := hrun
        -- Step BaseAndSkippedInv across s
        have hbi_next : BaseAndSkippedInv cfg r0 trN tr0 (visN.map (projVisEntry cfg))
            (s.next (runSteps pre tr_k')) := by
          cases s with
          | aliceStart a b idIdx regIdx h =>
            have hsv_sub : ∀ u ∈ stepView (.aliceStart a b idIdx regIdx h) (runSteps pre tr_k') false,
                u ∈ visN := by
              intro u hu
              apply hv_sub u
              rw [hvis_eq]; exact hu
            obtain ⟨hl1, hl2⟩ := aliceStart_newRandoms_lens hok hgwfN hsv_sub
            exact baseAndSkippedInv_aliceStart hc hbi_pre hok hleN_next hl1 hl2
          | bobStart b a kh regIdx mh pqIdx spqrIdx =>
            exact baseAndSkippedInv_bobStart hc hreal hHyps hr_pre hleN_pre hbi_pre hok
          | messageEncrypt me stIdx cLen pqIdx =>
            have hsend_mem : ∀ msg, lastSent (runSteps pre tr_k')
                ((Step.messageEncrypt me stIdx cLen pqIdx).next (runSteps pre tr_k')) = some msg →
                projTerm cfg msg ∈ prefixTerms r0 tr0 (visN.map (projVisEntry cfg)) := by
              intro msg hlast
              cases hcmd : evKg.cmd <;> rw [hcmd] at hfits <;> (try cases hfits)
              obtain ⟨out, hout⟩ := hexit
              unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts
              rw [hout, hcmd] at houts
              obtain ⟨u, hu_eq, hbme_u⟩ := houts
              have hu_vis : u ∈ v := by rw [hv_eq, hu_eq]; simp
              have hu_in_sv : u ∈ stepView (.messageEncrypt me stIdx cLen pqIdx)
                  (runSteps pre tr_k') (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg) := by
                rw [← hvis_eq]; exact hu_vis
              simp only [stepView, hok, ↓reduceIte, List.mem_append] at hu_in_sv
              have hu_send_mem : u ∈ encSendEntry (runSteps pre tr_k')
                  ((Step.messageEncrypt me stIdx cLen pqIdx).next (runSteps pre tr_k')) stIdx
                  (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg) := by
                have hkind_u : u.kind = .send := hbme_u.1.symm
                rcases hu_in_sv with (hdraw | hse) | hexp_u
                · exfalso
                  cases hnr : newRandoms (runSteps pre tr_k')
                      ((Step.messageEncrypt me stIdx cLen pqIdx).next (runSteps pre tr_k')) with
                  | nil => rw [hnr, encDraws] at hdraw; cases hdraw
                  | cons hd tl =>
                    rcases hd with ⟨m_t, m_sz⟩
                    rw [hnr, encDraws, List.mem_cons] at hdraw
                    rcases hdraw with rfl | htl
                    · simp at hkind_u
                    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp htl
                      simp [rngEntry] at hkind_u
                · exact hse
                · exfalso
                  have := exposures_kind_leak hexp_u; rw [this] at hkind_u; cases hkind_u
              obtain ⟨huk, hmsg_u⟩ := encSendEntry_msg_mem hlast hu_send_mem
              unfold prefixTerms principalTerms
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
              refine List.mem_flatMap.mpr ⟨projVisEntry cfg u, ?_, ?_⟩
              · rw [List.mem_filter]
                exact ⟨List.mem_map.mpr ⟨u, hv_sub u hu_vis, rfl⟩, by simp [projVisEntry, huk]⟩
              · exact List.mem_map.mpr ⟨msg, hmsg_u, rfl⟩
            exact baseAndSkippedInv_messageEncrypt hc hHyps hNe0 hsetup0 hr_pre hr_next
              hleN_next hle0_next hDepth hbi_pre hok hsend_mem
          | messageEncryptAbort me stIdx =>
            exact absurd hok (by rw [messageEncryptAbort_ok_false]; decide)
          | messageDecrypt me stIdx msgIdx pqIdx spqrIdx =>
            exact baseAndSkippedInv_messageDecrypt hc hHyps hNe0 hsetup0 hr_pre hleN_pre hle0_pre
              hDepth hbi_pre hok
          | messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
            exact baseAndSkippedInv_messageDecryptSkipped hc hHyps hNe0 hsetup0 hr_pre hleN_pre
              hle0_pre hDepth hbi_pre hok
          | _ =>
            cases hcls
        -- Step the rest of the trace
        have hids_next :
            (match evKg.exit, evKg.cmd with
              | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.Keygen.bundlePreKeyIdsKg evKg.input)
              | _, _ => idsKg') =
            DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg idsKg' evKg ∧
            (match ev0.exit, ev0.cmd with
              | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.bundlePreKeyIds ev0.input)
              | _, _ => ids0) =
            DY.Libsignal.Composed.Refinement.nextBundleIds ids0 ev0 := by
          obtain ⟨outKg, hexKg⟩ := hexit
          unfold checkRunEventCompat at hrun_c
          simp only [Bool.and_eq_true] at hrun_c
          have hcmd_eq : evKg.cmd = ev0.cmd := cmdEq_eq_true_iff.mp hrun_c.1.1.2
          have hmatch := hrun_c.2
          have hex0 : ∃ out0, ev0.exit = some (0, out0) := by
            cases hcmd : evKg.cmd <;> rw [hcmd] at hmatch hfits
            · cases hmatch
            · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              exact ⟨outKg, by rw [← hmatch.1.1.1.1.1.1.1.1, hexKg]⟩
            · simp only [Bool.and_eq_true] at hmatch
              have hme := hmatch.2
              rw [hexKg] at hme
              cases he0 : ev0.exit with
              | none => rw [he0] at hme; simp at hme
              | some p0 =>
                cases p0 with
                | mk c0 o0 =>
                  rw [he0] at hme
                  cases hc0 : c0 with
                  | zero => exact ⟨o0, rfl⟩
                  | succ n => rw [hc0] at hme; simp at hme
            · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              exact ⟨outKg, by rw [← hmatch.1.1, hexKg]⟩
          obtain ⟨out0, hex0⟩ := hex0
          rw [hexKg, hex0]
          cases hckg : evKg.cmd <;> cases hc0' : ev0.cmd <;>
            simp [DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg,
                  DY.Libsignal.Composed.Refinement.nextBundleIds, hckg, hc0'] at hcmd_eq ⊢
        have hrest_c' : checkEventsCompatAt cfg.ks cfg.w
            (DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg idsKg' evKg)
            (DY.Libsignal.Composed.Refinement.nextBundleIds ids0 ev0) evsKg' rest0 = true := by
          rw [← hids_next.1, ← hids_next.2]; exact hrest_c
        obtain ⟨hbi_end, hpt_vs, hts_vs⟩ :=
          ih hr_next hwf_ss hleN hle0 hvs_sub hrest_c' hbi_next
        have hts_v : ∀ u ∈ v, ∀ t ∈ u.terms, TermSafe cfg trN tr0 t := by
          intro u hu t ht
          have hts' := (stepView_terms_safe _ hr_pre hr_next hok u (hvis_eq ▸ hu)).1 t ht
          exact termSafe_mono cfg hleN_next hle0_next hts'
        have hpt_v : ∀ u ∈ v, u.kind = .pt →
            ∀ t ∈ u.terms, ∃ ts, t = randTerm ts 32 ∧ baseTotal cfg.w.withOpk ≤ ts := by
          intro u hu huk t ht
          have hno_pt : (∀ p, evKg.cmd ≠ .send p) → False := by
            intro hnsend
            rw [hv_eq, List.mem_cons, List.mem_append] at hu
            rcases hu with rfl | hdr | hout
            · have hk_inp := hbme_inp.1
              rw [huk] at hk_inp
              unfold DY.Libsignal.Composed.Refinement.Keygen.inputKindKg at hk_inp
              cases hcmd : evKg.cmd with
              | send p => exact hnsend p hcmd
              | init _ _ | recv _ | keygen _ _ =>
                rw [hcmd] at hk_inp; cases hk_inp
            · obtain ⟨pieces, hne_p, hflat_p, hf2⟩ := hdrs
              have : u.kind = .rng := by
                clear hv_eq hne_p hflat_p
                induction hf2 with
                | nil => cases hdr
                | cons hbme_d _ ihd =>
                  rcases List.mem_cons.mp hdr with rfl | htl
                  · exact hbme_d.1.symm
                  · exact ihd htl
              rw [this] at huk; cases huk
            · obtain ⟨_, hex⟩ := hexit
              unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts
              cases hcmd : evKg.cmd with
              | send p => exact hnsend p hcmd
              | init _ _ | keygen _ _ =>
                rw [hex, hcmd] at houts; rw [houts] at hout; cases hout
              | recv _ =>
                rw [hex, hcmd] at houts
                obtain ⟨o, ho, hbme_o⟩ := houts
                rw [ho, List.mem_singleton] at hout; subst hout
                rw [← hbme_o.1] at huk; cases huk
          cases s with
          | messageEncrypt me stIdx cLen pqIdx =>
            have hu_in : u ∈ stepView (.messageEncrypt me stIdx cLen pqIdx) (runSteps pre tr_k') true ++
                stepView (.messageEncrypt me stIdx cLen pqIdx) (runSteps pre tr_k') false := by
              rw [hvis_eq] at hu
              cases hwr : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg
              · rw [hwr] at hu; exact List.mem_append_right _ hu
              · rw [hwr] at hu; exact List.mem_append_left _ hu
            have hteq := messageEncrypt_pt_term hok u hu_in huk
            rw [hteq, List.mem_singleton] at ht; subst ht
            exact ⟨(runSteps pre tr_k').length, rfl, hr_pre.base_le⟩
          | messageEncryptAbort me stIdx =>
            exact absurd hok (by rw [messageEncryptAbort_ok_false]; decide)
          | aliceStart _ _ _ _ _ =>
            exact False.elim (hno_pt fun p hp => by rw [hp] at hfits; cases hfits)
          | bobStart _ _ _ _ _ _ _ =>
            exact False.elim (hno_pt fun p hp => by rw [hp] at hfits; cases hfits)
          | messageDecrypt _ _ _ _ _ =>
            exact False.elim (hno_pt fun p hp => by rw [hp] at hfits; cases hfits)
          | messageDecryptSkipped _ _ _ _ _ _ =>
            exact False.elim (hno_pt fun p hp => by rw [hp] at hfits; cases hfits)
          | _ =>
            cases hcls
        rw [runSteps_append, runSteps]
        refine ⟨hbi_end, ?_, ?_⟩
        · intro u hu huk t ht
          rcases List.mem_append.mp hu with h1 | h2
          · exact hpt_v u h1 huk t ht
          · exact hpt_vs u h2 huk t ht
        · intro u hu t ht
          rcases List.mem_append.mp hu with h1 | h2
          · exact hts_v u h1 t ht
          · exact hts_vs u h2 t ht
  | run0 hpre hrej hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre ss' evKg evsKg' vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    cases evs0_rem with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0 rest0 =>
      cases e0 with
      | env _ => simp [checkEventsCompatAt] at hcompat
      | run ev0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat
        obtain ⟨hrun_c, hrest_c⟩ := hcompat
        obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append_sr.mp hwf
        rw [runSteps_append] at hleN ⊢
        rw [List.map_append, runSteps_append] at hle0
        have hleN_pre : runSteps pre tr_k' ≤ trN := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN
        obtain ⟨hbi_pre, hr_pre⟩ := baseAndSkippedInv_invisible hc hpre hwf_pre hr_k hleN_pre hDepth hbi
        have hids_same :
            (match evKg.exit, evKg.cmd with
              | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.Keygen.bundlePreKeyIdsKg evKg.input)
              | _, _ => idsKg') = idsKg' ∧
            (match ev0.exit, ev0.cmd with
              | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.bundlePreKeyIds ev0.input)
              | _, _ => ids0) = ids0 := by
          have hneKg : ∀ out, evKg.exit ≠ some (0, out) := hrej
          have hne0 : ∀ out, ev0.exit ≠ some (0, out) := by
            intro out h0
            unfold checkRunEventCompat at hrun_c
            simp only [Bool.and_eq_true] at hrun_c
            have hmatch := hrun_c.2
            cases hcmd : evKg.cmd <;> rw [hcmd] at hmatch
            · cases hmatch
            · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              exact hneKg out (hmatch.1.1.1.1.1.1.1.1.trans h0)
            · simp only [Bool.and_eq_true] at hmatch
              have hme := hmatch.2
              rw [h0] at hme
              cases heKg : evKg.exit with
              | none => rw [heKg] at hme; simp at hme
              | some pKg =>
                cases pKg with
                | mk cKg oKg =>
                  rw [heKg] at hme
                  cases hc0 : cKg with
                  | zero => exact hneKg oKg (hc0 ▸ heKg)
                  | succ n => rw [hc0] at hme; simp at hme
            · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              exact hneKg out (hmatch.1.1.trans h0)
          constructor
          · cases hex : evKg.exit with
            | none => rfl
            | some p =>
              cases p with | mk c o =>
              cases hc0 : c with
              | zero => exact absurd (hc0 ▸ hex) (hneKg o)
              | succ _ => rfl
          · cases hex : ev0.exit with
            | none => rfl
            | some p =>
              cases p with | mk c o =>
              cases hc0 : c with
              | zero => exact absurd (hc0 ▸ hex) (hne0 o)
              | succ _ => rfl
        have hrest_c' : checkEventsCompatAt cfg.ks cfg.w idsKg' ids0 evsKg' rest0 = true := by
          rw [← hids_same.1, ← hids_same.2]; exact hrest_c
        exact ih hr_pre hwf_ss hleN hle0 hvis_sub hrest_c' hbi_pre
  | env hpre henv hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' eKg evsKg' v vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    cases evs0_rem with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0' rest0 =>
      cases e0' with
      | run _ => simp [checkEventsCompatAt] at hcompat
      | env e0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat
        obtain ⟨⟨heq_e, hclean⟩, hrest_c⟩ := hcompat
        have heq_e' : eKg = e0 := envEventEq_eq_true_iff.mp heq_e
        obtain ⟨hwf_pre, _, hloc_s, hwf_ss⟩ := stepsWF_append_sr.mp hwf
        rw [runSteps_append, runSteps] at hleN ⊢
        rw [List.map_append, List.map_cons, runSteps_append, runSteps] at hle0
        have hleN_next : s.next (runSteps pre tr_k') ≤ trN :=
          DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN
        have hleN_pre : runSteps pre tr_k' ≤ trN :=
          DY.Trace.le_trans _ _ _ (step_le_next s _) hleN_next
        have hle0_next : (projStep cfg s).next (runSteps (pre.map (projStep cfg)) tr0_k) ≤ tr0 :=
          DY.Trace.le_trans _ _ _ (runSteps_le (ss'.map (projStep cfg)) _) hle0
        have hle0_pre : runSteps (pre.map (projStep cfg)) tr0_k ≤ tr0 :=
          DY.Trace.le_trans _ _ _ (step_le_next (projStep cfg s) _) hle0_next
        obtain ⟨hbi_pre, hr_pre⟩ := baseAndSkippedInv_invisible hc hpre hwf_pre hr_k hleN_pre hDepth hbi
        have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre tr_k')) :=
          traceDepthLe_of_le hleN_next hDepth
        have hv_sub : ∀ u ∈ v, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_left _ hu)
        have hvs_sub : ∀ u ∈ vs, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_right _ hu)
        obtain ⟨_, _, _, hr_next, _, _⟩ :=
          envMatches_proj hHyps hM4 hregA hr_pre hloc_s hd_next
            (fun u hu => (hVisDep u (hv_sub u hu)).1) henv heq_e' hclean
        cases eKg with
        | leak p k =>
          have hexp := env_leak_is_expose hHyps hr_pre hclean henv
          obtain ⟨_, _, _, hvis_eq, u0, hu0_eq, hbme_u0⟩ := henv
          have hok : s.ok (runSteps pre tr_k') = true :=
            expose_ok_of_stepView_cons hexp (hu0_eq ▸ hvis_eq.symm)
          have hbi_next := baseAndSkippedInv_expose hc hHyps hNe0 hsetup0 hr_pre hleN_pre hle0_pre
            hDepth hbi_pre hexp hok
          obtain ⟨hbi_end, hpt_vs, hts_vs⟩ :=
            ih hr_next hwf_ss hleN hle0 hvs_sub hrest_c hbi_next
          refine ⟨hbi_end, ?_, ?_⟩
          · intro u hu huk t ht
            rcases List.mem_append.mp hu with h1 | h2
            · rw [hu0_eq, List.mem_singleton] at h1; subst h1
              rw [← hbme_u0.1] at huk; cases huk
            · exact hpt_vs u h2 huk t ht
          · intro u hu t ht
            rcases List.mem_append.mp hu with h1 | h2
            · exact termSafe_mono cfg hleN_next hle0_next
                ((stepView_terms_safe false hr_pre hr_next hok u (hvis_eq ▸ h1)).1 t ht)
            · exact hts_vs u h2 t ht
        | breakDH | breakKEM | invertDH _ _ | invertKEM _ _ | registerCorrupt _ _ =>
          simp [checkEnvEventClean] at hclean
  | clear hrest ih =>
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    simp only [checkEventsCompatAt] at hcompat
    exact ih hr_k hwf hleN hle0 hvis_sub hcompat hbi

/-! ### 4d. Main `.send` Memo Collision Projection (`MemoCollisionOnKeygen → MemoCollisionOn`) -/

private theorem memoCollisionOnKeygen_send_to_legacy_core {Rel : Inputs → Option Outcome → Prop}
    (cfg : ProjCfg)
    {kb : KeygenBoot Rel cfg.ks} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen cfg.interp)
    (hreal : RealPrimsMatchKg cfg.interp)
    (hcompat : KeygenCompatLegacy cfg.ks cfg.w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat cfg.ks cfg.w evs₁Kg evs₁0 = true)
    (hexp : ExplainsKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks kb cfg.SN
      cfg.gN ssN visN evs₁Kg)
    (hHyps : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hDepth : TraceDepthLe cfg.M (runTraceN cfg.ks ssN))
    (hVisDepth : ∀ v ∈ visN, (∀ t ∈ v.terms, termDepth t ≤ cfg.M) ∧
      ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ cfg.M)
    (hRel : TraceRel cfg (runTraceN cfg.ks ssN)
      (runTrace (compRecordsReal cfg.interp' cfg.w)
        (padNetSteps cfg ++ ssN.map (projStep cfg))))
    (hpt_eq : cfg.gN.σ (runTraceN cfg.ks ssN).length 32 = ptBytes)
    (hpt_len32 : ptBytes.length ≠ 32) (hpt_len64 : ptBytes.length ≠ 64)
    (hcolKg : MemoCollisionOnKeygen cfg.interp cfg.ks cfg.SN cfg.gN
      (fun u => u.AttackerKnows (runTraceN cfg.ks ssN)) (runTraceN cfg.ks ssN) visN
      [randTerm (runTraceN cfg.ks ssN).length 32] [randTerm (runTraceN cfg.ks ssN).length 32]) :
    let r0 := compRecordsReal cfg.interp' cfg.w
    let ss0 := padNetSteps cfg ++ ssN.map (projStep cfg)
    let tr0 := runTrace r0 ss0
    let vis0 := visN.map (projVisEntry cfg)
    MemoCollisionOn cfg.interp' r0 cfg.S0 (projGhost cfg)
      (fun u => u.AttackerKnows tr0) tr0 vis0
      [randTerm tr0.length 32] [randTerm tr0.length 32] := by
  intro r0 ss0 tr0 vis0
  let trN := runTraceN cfg.ks ssN
  have hNe0 : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  have hA : cfg.ks.alice = "alice" := hcompat.1
  have hB : cfg.ks.bob = "bob" := hcompat.2.1
  have hnA : cfg.ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA := hcompat.2.2.2.2.2.2.2.2.2.1
  have hsetup0 : setupTrace r0 ≤ tr0 := runSteps_le ss0 (setupTrace r0)
  have hr_setup : TraceRel cfg (setupTraceN cfg.ks) (runSteps (padNetSteps cfg) (setupTrace r0)) :=
    traceRel_setup cfg r0 hA hB hNe0 rfl hnA hnB hM4
  obtain ⟨hbi_end, hpt_vis, hts_vis⟩ :=
    baseAndSkippedInv_of_matchesEventsAtKeygen (cfg := cfg) hc hreal hHyps hM4 hA hB hregA hsetup0 hexp.2.2.1
      hDepth hVisDepth hexp.2.2.2.2 hr_setup hexp.2.2.2.1.2.2.1
      (by dsimp only [trN, runTraceN]; exact DY.Trace.le_refl _)
      (by dsimp only [tr0, runTrace, ss0]; rw [runSteps_append])
      (fun _ hu => hu) hevs (baseAndSkippedInv_setup hc hHyps)
  have hlen_eq : tr0.length = trN.length := hRel.len_eq
  have hbase_le : baseTotal cfg.w.withOpk ≤ trN.length := hRel.base_le
  -- Unpack hcolKg
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hne_sh, _, hx₁_pt, _, hbytes_eq⟩ := hcolKg
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx₁_new
  rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₁_new
  simp only [List.mem_singleton] at hx₁_new
  subst hx₁_new
  dsimp only at hne_sh hx₁_pt hbytes_eq
  have hx₁_in_pts : randTerm trN.length 32 ∈ plaintextTermsKg visN ++ [randTerm trN.length 32] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hx₂_not_pt, hx₂_inj, hx₂_not_know⟩ := hx₁_pt hx₁_in_pts
  have hx₂_not_new : x₂ ∉ [randTerm trN.length 32].flatMap
      (fun t => (gamma' cfg.interp cfg.SN cfg.gN t).memo) := by
    intro hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem
    rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hmem
    simp only [List.mem_singleton] at hmem
    subst hmem; exact hx₂_not_pt hx₁_in_pts
  have hx₂_pre : x₂ ∈ (prefixTermsKeygen cfg.ks trN visN).flatMap
      (fun t => (gamma' cfg.interp cfg.SN cfg.gN t).memo) := by
    rcases List.mem_append.mp hx₂_terms with h1 | h2
    · exact h1
    · exact absurd h2 hx₂_not_new
  obtain ⟨w_t, hw_mem, hx₂_in_w⟩ := List.mem_flatMap.mp hx₂_pre
  have hx₂_col : IsSendColEntry trN x₂ := by
    refine ⟨hx₂_inj, hx₂_not_know, ?_, ?_⟩
    · rw [← hbytes_eq, hpt_eq]; exact hpt_len32
    · rw [← hbytes_eq, hpt_eq]; exact hpt_len64
  -- Project x₂ to prefixTerms r0 tr0 vis0 across all 4 sources of prefixTermsKeygen
  have hFill_end : ∀ u, u.AttackerKnows trN → MemoProjectsToPrefix cfg r0 trN tr0 vis0 u :=
    fun u hu => memoProjects_attackerKnows hc (DY.Trace.le_refl trN) hbi_end.1 hu
  have hproj_x₂ : SafeTerm cfg x₂.1 ∧ termDepth x₂.1 ≤ cfg.M ∧
      FillAllowed cfg (·.AttackerKnows trN) x₂.1 ∧
      (projTerm cfg x₂.1,
        (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x₂.1)).shape,
        x₂.2.2) ∈
        (prefixTerms r0 tr0 vis0).flatMap fun w =>
          (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
    unfold prefixTermsKeygen principalTermsKeygen at hw_mem
    rcases List.mem_append.mp hw_mem with hprin | hpt_m
    · rcases List.mem_append.mp hprin with hss_m | hsec_m
      · rcases List.mem_append.mp hss_m with hsend_m | hst_m
        · -- Source 1: visN .send terms
          obtain ⟨v, hv_f, ht_v⟩ := List.mem_flatMap.mp hsend_m
          rw [List.mem_filter] at hv_f
          obtain ⟨hv_in, hv_kind⟩ := hv_f
          have hts := hts_vis v hv_in w_t ht_v
          have hdep := (hVisDepth v hv_in).1 w_t ht_v
          have hmp_w : MemoProjectsToPrefix cfg r0 trN tr0 vis0 w_t := by
            refine memoProjects_of_projMemo hc hHyps (DY.Trace.le_refl trN) hFill_end w_t ?_
              hts.1 hdep hts.2.2.1
            intro y hy _ _
            refine List.mem_flatMap.mpr ⟨projTerm cfg w_t, ?_, hy⟩
            unfold prefixTerms principalTerms
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
            refine List.mem_flatMap.mpr ⟨projVisEntry cfg v, ?_, List.mem_map.mpr ⟨w_t, ht_v, rfl⟩⟩
            rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨v, hv_in, rfl⟩, by simpa [projVisEntry] using hv_kind⟩
          exact hmp_w x₂ hx₂_in_w hx₂_col
        · -- Source 2: storedStatesN ks trN
          obtain ⟨ls, hls_in, rfl⟩ := List.mem_map.mp hst_m
          obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hls_in
          obtain ⟨f, hf_in, hx₂_f⟩ := serialize_localTR_memo_fields cfg.interp cfg.SN cfg.gN ls hx₂_in_w hx₂_inj
          exact stored_trState_fields_memoProjects hc hHyps hNe0 hsetup0 hRel
            (DY.Trace.le_refl trN) (DY.Trace.le_refl tr0) hDepth hbi_end.1 hget hf_in x₂ hx₂_f hx₂_col
      · -- Source 3: storedSecretsKg trN (all setup randTerms of len 32/64 → impossible!)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec_m
        cases hget : trN.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          have hx₂_sk := serialize_pqxdh_memo_elim cfg.interp cfg.SN cfg.gN ls hx₂_in_w hx₂_inj
          have hrl := projHyps_setup_rand_lens hHyps
          rcases hRel.pqSt_trN i ls hget with
            ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
            ⟨hw, _, rfl⟩ | ⟨hw, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl (hrl.2.2.2.2.2.2.2.2.2.2 hw).1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 hw).2.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inl hrl.2.2.2.2.2.2.1)) x₂ hx₂_sk hx₂_col
          · exact randTerm_memoProjects_of_len cfg r0 trN tr0 vis0 (Or.inr (Or.inr hrl.2.2.2.2.2.2.2.2.1)) x₂ hx₂_sk hx₂_col
    · -- Source 4: plaintextTermsKg visN (contradicts x₂.1 ∉ pts!)
      exfalso
      obtain ⟨v, hv_f, ht_v⟩ := List.mem_flatMap.mp hpt_m
      rw [List.mem_filter] at hv_f
      obtain ⟨ts, rfl, _⟩ := hpt_vis v hv_f.1 (beq_iff_eq.mp hv_f.2) w_t ht_v
      rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₂_in_w
      simp only [List.mem_singleton] at hx₂_in_w
      have hx₂1 : x₂.1 = randTerm ts 32 := congrArg Prod.fst hx₂_in_w
      exact hx₂_not_pt (List.mem_append_left _ (hx₂1 ▸ hpt_m))
  obtain ⟨hs_x₂, hd_x₂, hf_x₂, hy₂_in⟩ := hproj_x₂
  -- Construct the legacy MemoCollisionOn witness!
  have hnot11 : (trN.length, 32) ≠ (11, 64) ∧ (trN.length, 32) ≠ (16, 64) ∧ (trN.length, 32) ≠ (17, 64) :=
    ⟨fun h => by injection h; omega, fun h => by injection h; omega, fun h => by injection h; omega⟩
  have hσ0 : (projGhost cfg).σ tr0.length 32 = cfg.gN.σ trN.length 32 := by
    rw [hlen_eq]
    simp only [projGhost, hnot11.1, hnot11.2.1, hnot11.2.2, ↓reduceIte]
  let y₁ : DY.Bytes × DY.Bytes × HwBytes :=
    (randTerm tr0.length 32, randTerm tr0.length 32, cfg.gN.σ trN.length 32)
  let y₂ : DY.Bytes × DY.Bytes × HwBytes :=
    (projTerm cfg x₂.1,
     (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x₂.1)).shape,
     x₂.2.2)
  have hy₂_not_pt : y₂.1 ∉ plaintextTerms vis0 ++ [randTerm tr0.length 32] := by
    intro hy₂_pt
    rcases List.mem_append.mp hy₂_pt with hvis0_pt | hnew0_pt
    · obtain ⟨v0, hv0_f, ht0_v⟩ := List.mem_flatMap.mp hvis0_pt
      rw [List.mem_filter] at hv0_f
      obtain ⟨v, hv_in, rfl⟩ := List.mem_map.mp hv0_f.1
      obtain ⟨t, ht_in, ht_proj⟩ := List.mem_map.mp ht0_v
      have hvk : v.kind = .pt := beq_iff_eq.mp hv0_f.2
      obtain ⟨ts, rfl, hge_ts⟩ := hpt_vis v hv_in hvk t ht_in
      have hx₂_eq_t : x₂.1 = randTerm ts 32 :=
        projTerm_inj cfg (Nat.le_trans (by decide : 1 ≤ 4) hM4)
          hs_x₂ hd_x₂ (safeTerm_randTerm_ge cfg hge_ts) (by unfold randTerm; rw [termDepth_rand]; omega) ht_proj.symm
      apply hx₂_not_pt
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, ?_, hx₂_eq_t ▸ ht_in⟩)
      rw [List.mem_filter]; exact ⟨hv_in, by simp [hvk]⟩
    · simp only [List.mem_singleton] at hnew0_pt
      have hpt_r : projTerm cfg (randTerm trN.length 32) = randTerm tr0.length 32 := by
        rw [projTerm_randTerm, hlen_eq]
      have hx₂1_eq : x₂.1 = randTerm trN.length 32 :=
        projTerm_inj cfg (Nat.le_trans (by decide : 1 ≤ 4) hM4)
          hs_x₂ hd_x₂ (safeTerm_randTerm_ge cfg hbase_le) (by unfold randTerm; rw [termDepth_rand]; omega)
          (hnew0_pt.trans hpt_r.symm)
      exact hx₂_not_pt (List.mem_append_right _ (by dsimp only [trN] at hx₂1_eq; simp [hx₂1_eq]))
  refine ⟨y₁, ?_, y₂, List.mem_append_left _ hy₂_in, ?_, Or.inl (assumedInjective_randTerm_nz _ 32 (by decide)), ?_, ?_, hbytes_eq⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0), hσ0]
    exact List.mem_singleton_self _
  · -- y₁.2.1 ≠ y₂.2.1
    intro hsh_eq
    have hpt_eq' : projTerm cfg x₂.1 = randTerm tr0.length 32 :=
      gamma'_shape_eq_rand_imp _ _ _ _ hsh_eq.symm
    have hpt_r : projTerm cfg (randTerm trN.length 32) = randTerm tr0.length 32 := by
      rw [projTerm_randTerm, hlen_eq]
    have hx₂1_eq : x₂.1 = randTerm trN.length 32 :=
      projTerm_inj cfg (Nat.le_trans (by decide : 1 ≤ 4) hM4)
        hs_x₂ hd_x₂ (safeTerm_randTerm_ge cfg hbase_le) (by unfold randTerm; rw [termDepth_rand]; omega)
        (hpt_eq'.trans hpt_r.symm)
    have hself := (memo_entry_self cfg.interp cfg.SN cfg.gN w_t x₂ hx₂_in_w).1
    rw [hx₂1_eq, gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hself
    exact hne_sh hself.symm
  · -- y₁.1 ∈ pts0 → y₂.1 ∉ pts0 ∧ assumedInjective y₂.1 ∧ ¬ y₂.1.AttackerKnows tr0
    intro _
    refine ⟨hy₂_not_pt, assumedInjective_projTerm cfg hRel.extra_known hx₂_not_know hx₂_inj, ?_⟩
    intro hk0
    have hkN := traceRel_attackerKnows_bwd (Nat.le_trans (by decide : 1 ≤ 4) hM4) hRel hk0
    rw [unprojTerm_projTerm cfg _ (Nat.le_trans (by decide : 1 ≤ 4) hM4) x₂.1 hs_x₂ hd_x₂ hf_x₂] at hkN
    exact hx₂_not_know hkN
  · -- y₂.1 ∈ pts0 → False
    intro h; exact absurd h hy₂_not_pt

/-- **Block 2 Core Theorem (`.send` Memo-Collision Projection, Unconditional Across All 31 Bugs):**
If `ev.input` on a `.send` event has length `∉ {32, 64}` and `(gN, ssN, visN)` explains `evs₁Kg`
(compatible with `evs₁0`), then a keygen `MemoCollisionOnKeygen` on `ptEntryAtKg (runTraceN ks ssN)`
projects directly to a legacy `MemoCollisionOn` on `ptEntryAt (runTrace r0 ss0)` under
`(projGhost cfg, ss0, vis0)`! -/
theorem memoCollisionOnKeygen_send_to_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {M : Nat} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hp : ProjectedExplainsAt M interp ks w gN ssN visN evs₁0)
    (hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ptBytes)
    (hpt_len32 : ptBytes.length ≠ 32) (hpt_len64 : ptBytes.length ≠ 64)
    (hcolKg : MemoCollisionOnKeygen interp ks (realOpaqueSem interp) gN
      (fun u => u.AttackerKnows (runTraceN ks ssN)) (runTraceN ks ssN) visN
      [randTerm (runTraceN ks ssN).length 32] [randTerm (runTraceN ks ssN).length 32]) :
    let cfg : ProjCfg := ⟨interp, ks, w, gN, M⟩
    let r0 := compRecordsReal cfg.interp' w
    let ss0 := padNetSteps cfg ++ ssN.map (projStep cfg)
    let tr0 := runTrace r0 ss0
    let vis0 := visN.map (projVisEntry cfg)
    MemoCollisionOn cfg.interp' r0 cfg.S0 (projGhost cfg)
      (fun u => u.AttackerKnows tr0) tr0 vis0
      [randTerm tr0.length 32] [randTerm tr0.length 32] :=
  memoCollisionOnKeygen_send_to_legacy_core ⟨interp, ks, w, gN, M⟩ hc hreal hcompat hevs hexp
    hp.hHyps hp.hM4 hp.hDepth
    (fun _ hv => ⟨fun _ ht => Nat.le_trans (visEntry_term_depth hv ht) hp.hVisDepth,
      fun _ hl _ hek => Nat.le_trans (StepSim.visEntry_preKeyInner_depth hv hl hek) hp.hVisDepth⟩)
    hp.hRel hpt_eq hpt_len32 hpt_len64 hcolKg

/-- Direct refutation of `NextEventCollidesKeygen` on `.send` whenever legacy `MemoCollisionOn` is
known to be false on the projected `(projGhost cfg, ss0, vis0)`. -/
theorem not_nextEventCollidesKeygen_send_of_legacy_noMemo {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hcmd : ev.cmd = .send peer)
    (hpt_len32 : ev.input.length ≠ 32) (hpt_len64 : ev.input.length ≠ 64)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hnoMemo : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 →
      RealSpqrMatch S →
      Explains interp' r0 S g0 ss0 vis0 evs₁0 →
      g0.σ (runTrace r0 ss0).length 32 = ev.input →
      ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
          (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
          [randTerm (runTrace r0 ss0).length 32]) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ev := by
  intro hnext
  unfold NextEventCollidesKeygen at hnext
  rw [hcmd] at hnext
  obtain ⟨hbme, hcol_all⟩ := hnext
  have hcol_gN := hcol_all gN ⟨rfl, visN, hexp⟩
  obtain ⟨_, hmap⟩ := hbme
  simp only [ptEntryAtKg, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  have hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ev.input := by
    rw [← hmap]; unfold gamma
    rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)]
  obtain ⟨M, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hevs hexp
  have hcol0 := memoCollisionOnKeygen_send_to_legacy hc hreal hcompat hevs hexp hp hpt_eq
    hpt_len32 hpt_len64 hcol_gN
  have hσ0 : (projGhost ⟨interp, ks, w, gN, M⟩).σ
      (runTrace (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
        (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩))).length 32 =
      ev.input := by
    rw [hp.hRel.len_eq]
    have hnot : ((runTraceN ks ssN).length, 32) ≠ (11, 64) ∧
        ((runTraceN ks ssN).length, 32) ≠ (16, 64) ∧
        ((runTraceN ks ssN).length, 32) ≠ (17, 64) :=
      ⟨fun h => by injection h; omega, fun h => by injection h; omega, fun h => by injection h; omega⟩
    simp only [projGhost, hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte]
    exact hpt_eq
  exact hnoMemo _ _ _ _ _ _
    (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
    (realSpqrMatch_bridgeSem interp ks) hp.hExp0 hσ0 hcol0

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
