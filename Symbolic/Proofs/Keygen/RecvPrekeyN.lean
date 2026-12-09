/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieAuxPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.BaseAttackerKnowledge
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Keygen.SlotEnv
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReachBob
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1bPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1cPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1cPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewContract
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewParams
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieBundle
import Symbolic.Proofs.Swarm.CREF.MacInv
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainG1bAux
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit
import Symbolic.Proofs.Swarm.CREF.TR.G1.DhSafe
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.IkShapeId
import Symbolic.Proofs.Swarm.CREF.TR.G1.KdfProvNon01
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineShapeModKemInv
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpqrRkForgedMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.DyWP.TraceWP
import Symbolic.Proofs.DyWP.GhostFrame

/-!
# Multi-Key Bob Pre-Key Receive Explanation (`0 ≤ nB ≤ 100`, `S06`)

Generalizes Bob-side `RecvPrekeyNew` / `bobTrials` / `KyberMismatchOn` / `KeyInDir` /
`InvertsGuarded` to dispatch `kpkId = 1` (last-resort Kyber, `.base-keys` replay log) versus
`kpkId ∈ 2..=nB+1` (one-time Kyber, checking non-empty file before consumption and emptying
afterward) and `opkId ∈ 1..=nB` (one-time X25519 pre-key, checking consumption).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.RecvPrekeyN

open scoped DY.Libsignal.Composed
open CryptoGames.LibsignalSession (IdentityKey SessionState SignalMessage initializeRecipientSession)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics Step VisEntry clamp ecKey gamma gamma' kyberKey newIndices pubBytes
  randTerm runSteps
)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen (
  ActiveBobBaseKeyMatchesKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg ExplainsKeygen
  ExternContractsHoldKeygen FreshKyberPreKeyOnKg GhostAndSemMatchKeygenSetup InputsForKg
  KeygenBoot KeygenSetup KeygenSetupWF KyberMismatchOnKeygen MatchesEventsAtKeygen ModelRunWFN
  NextEventCollidesKeygen PreKeyRepKg ReadCollisionKeygen RealPrimsMatchKg RunRejectedKg
  TrialCtxKg ValidCallKeygen activeBobBaseKeyKg allKeygenKemSeeds bobDoneLrBaseKeysKg
  bobDonePqPksKg bobOpkTerm? bobPqskTerm? bobTrialsKeygen genPrekeyPairs keygenCoins32
  keygenCoinsLen keygenIkSec keygenKyberSeed? keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec
  keygenOpkSec? keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce keygenSpkSec
  nextBobBaseKeyKg partyCoins32 partyKemSeeds realOpaqueSem realXeddsaSignSym runEventOfKg
  runTraceN setupActN setupRandomsAtN setupTraceN trialTermsKg
)
open DY.Libsignal.PQXDH (
  BobKeyHandles HandshakeKeys PQXDHEvent PQXDHState agree errToOption opkUsedB pqxdhIkm pqxdhKdf
  serializedIk
)
open DY.Libsignal.PQXDH.Refinement (
  PreKeyFields kyberDecapsSymbol kyberEncapsSymbol parsePreKey preKeySpqrIndex
)
open DY.Libsignal.TripleRatchet (
  RecvChain TRSignalMsg computeMac consumeMessageKey createChain messageVersion skippedSeeds
  trMsgKeys
)
open CryptoVerification.E2E (
  PreKeyMessageFields ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey keyPairOf
  modelPrims ofU8 pqxdhSpqrSession wirePrekey
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty markKyberUsed preKeysNamedBy realPEParams
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  PartyInvN PqDirInvN coinsOfParty coinsOfParty_bob expectedKyberKey markKyberUsed_of_partyInvN
  peerIkSecOf_bob peerId_eq_of_trusts_partyInvN preKeysNamedBy_of_partyInvN
)
open Symbolic.Swarm.CREF (StOpt bobOpkPk_eq)
open Symbolic.Swarm.CREF.Cli (
  ecKey_pubBytes_eq_djbKey_keyPairOf externContractsHoldCli_interpOfParams gamma_interpOfParams
  hmacFnOf_interpOfParams interpOfParams interpOfParams_other kyberDecapsBytes_interpOfParams
  mlkemOf_interpOfParams modelAgree_interpOfParams pubBytes_interpOfParams
  sha256CompressFunction_interpOfParams
)
open Symbolic.Swarm.CREF.Cli.Slots (
  acceptSt0ModelInvs_of_initializeRecipientSession bobSaltSeed_keys_of_st0Invs
  isCanonical_modelPrims_inv keyPairOf_bytesToVec_privateKey_eq_ofFn ofU8_toU8_id
  rpkModelHookBridge_interpOfParams rpkNew_acceptKeys_eq_pqxdhKdfBytes
  rpkNew_acceptKeys_some_guards signalMessage_tryFrom_ok_serialized_and_len
  spqrPq_init_b2a_eq_spqrInitOf theirId_eq_of_idPub_toList toU8_ofU8_id
  tryDecryptFromRecord_ok_to_emptyAsNone u8Vec_toU8_of_length vector_eq_ofFn_getD_of_toList_eq
  verifyMac_true_imp_bobExpectedMacBytes version_eq_four_of_st0_eq
  x25519_modelPrims_keyPairOf_bytesToVec
)
open Symbolic.Swarm.CREF.Stage1Kyber (
  errToOption_kemDecap_eq_some_iff gamma'_pack_random gamma_kemEncap_fst gamma_kemEncap_snd
  gamma_kemPk_eq gamma_kemRejKey_eq
)
open Symbolic.Swarm.CREF.TR (
  EvE NetE RndE Runs StE at?_append_eq at?_append_of_lt
  runs_registerIdentity_a runs_registerIdentity_b setupTr1 setupTr2 setupTr2_at?_9
)

open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E (LocalIdentity toU8 u8Vec vecU8)
open DY.DiffieHellman (attacker_knows_dh)
open DY.Libsignal.Composed.Refinement (StepsWF concretizeAll concretizeRandom kyberDecapsBytes litOf
  node secretBytes stepView)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli ModelAgree)
open DY.Libsignal.Composed.Refinement.Keygen (BundlePreKeyIdsKg GhostWFKeygen MacTagForgeryOrCollisionKg
  MemoCollisionOnKeygen availableStatesKeygen honestSaltsOfKeygen inputKindKg plaintextTermsKg
  preKeyRepresentationsOnKeygen spqrHeadedKg)
open DY.Libsignal.PQXDH (PreKeyMsgHandles isCanonicalKey pqxdhLabel)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionFree parsePreKeyWire)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol sha256CompressFunction trWireBytes)
open DY.Libsignal.TripleRatchet (TRState chainKeyAt hkdfBlock1 litByte maxForwardJumps parseTrSignalMsg
  spqrB2A zeroSalt)
open DY.ReachabilityConfig (HasStep)
open SignalPqxdh.Model (acceptKeys)
open Symbolic.Swarm.COMPOSED.CompInv (AliceSlot SpqrInv)
open Symbolic.Swarm.CREF (CBadGammaAgree CBadSigmaFrame bobStartTr)
open Symbolic.Swarm.CREF.CliPure (ckOut ckOut_ne_hkdfBlock1 createChain_snd_eq pqxdhKdf_ck_eq
  rpk_getMessageSentAt_of_at? spineRk_chainKeyAt spineRk_ckOut spineRk_mono
  x25519LowOrder_false_of_gamma_notLow)
open Symbolic.Swarm.CREF.G1bAux (spineRk_of_chainKeyAt)
open Symbolic.Swarm.CREF.TR (attackerKnows_of_at?_network bobExpectedMacBytes bobSaltSeedBytes
  createChainKeyBytes dhAgreeBytes gamma_agree gamma_dhPk pqxdhIkmBytes)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt traceEntriesLt_of_reachable)
open Symbolic.Swarm.CREF.TR.G1 (attackerKnows_chainKeyAt_srk chainKeyAt_succ_eq_kdfCk_fst
  concat_injective consumeMessageKey_eq_spine gamma_eq_of_shape_eq gamma_kdfExtract_tr
  kdfExtract_injective notSpqrHeaded)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Swarm.CREF.TR.G1.Spine (AliceKemLen32 EkAt IkAt IkmRoleHoles LoggedIkmRk OpkAt SpineRk
  SpkAt ak_concat ak_hkdfBlock2 ak_hmac ak_lit ak_split attackerKnows_x25519Key ekAt_ikAt_false
  loggedIkmRk_roleHoles no7_lit randTerm32_injective shape_concat_ne_dh shape_lit_wr_ne_pq
  shape_literal_ne_dh spStateRk_of_trStoredAt)
open Symbolic.Swarm.CREF.TR.RecvRep (gamma_litOf knows_litOf)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

/-! ## 1. Coin-Slice Lengths, Index Dispatch, `setupTraceN` Layout, and `bobKeyHandlesOf` -/

private theorem slice_length_of_le (xs : HwBytes) (off len : Nat) (h : off + len ≤ xs.length) :
    (DY.Libsignal.Refinement.slice xs off len).length = len := by
  unfold DY.Libsignal.Refinement.slice
  simp only [List.length_take, List.length_drop]
  omega

private theorem clamp_length (xs : HwBytes) : (clamp xs).length = xs.length := by
  unfold clamp
  split
  · simp
  · rfl

theorem keygenIkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenIkSec coins).length = 32 := by
  unfold keygenIkSec
  rw [clamp_length]
  exact slice_length_of_le coins 0 32 (by simp [keygenCoinsLen] at h; omega)

theorem keygenSpkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenSpkSec coins).length = 32 := by
  unfold keygenSpkSec
  rw [clamp_length]
  exact slice_length_of_le coins 36 32 (by simp [keygenCoinsLen] at h; omega)

theorem keygenOpkSec_length {coins : HwBytes} {n k : Nat} (h : coins.length = keygenCoinsLen n) (hk : k < n) :
    (keygenOpkSec coins k).length = 32 := by
  unfold keygenOpkSec
  rw [clamp_length]
  exact slice_length_of_le coins (452 + 352 * k) 32 (by simp [keygenCoinsLen] at h; omega)

theorem bobPqskTerm?_ot (ks : KeygenSetup) {idx : Nat} (hn : ks.nB ≤ 100) (hidx : idx < ks.nB) :
    bobPqskTerm? ks (BitVec.ofNat 32 (idx + 2)) = some (randTerm (26 + 10 * idx) 64) := by
  have hto : (BitVec.ofNat 32 (idx + 2)).toNat = idx + 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne : BitVec.ofNat 32 (idx + 2) ≠ 1#32 := by
    intro heq
    have := congrArg BitVec.toNat heq
    rw [hto] at this
    simp at this
  unfold bobPqskTerm?
  simp only [hne, ↓reduceIte, hto]
  have hcond : 2 ≤ idx + 2 ∧ idx + 2 ≤ ks.nB + 1 := by omega
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]

private theorem keygenKyberSeed?_eq_some_iff {coins : HwBytes} {n : Nat} {kid : BitVec 32} {seed : HwBytes} :
    keygenKyberSeed? coins n kid = some seed ↔ (kid = 1#32 ∧ seed = keygenLrKyberSeed coins) ∨
      (2 ≤ kid.toNat ∧ kid.toNat ≤ n + 1 ∧ seed = keygenOtKyberSeed coins (kid.toNat - 2)) := by
  unfold keygenKyberSeed?
  by_cases h1 : kid = 1#32
  · subst h1
    simp [eq_comm]
  · simp only [h1, ↓reduceIte, false_and, false_or]
    by_cases h2 : 2 ≤ kid.toNat ∧ kid.toNat ≤ n + 1
    · simp [h2, eq_comm]
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨hge, hle, _⟩
      exact h2 ⟨hge, hle⟩

private theorem bobPqskTerm?_eq_some_iff {ks : KeygenSetup} {kid : BitVec 32} {t : DY.Bytes} :
    bobPqskTerm? ks kid = some t ↔ (kid = 1#32 ∧ t = randTerm 16 64) ∨ (2 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1 ∧
        t = randTerm (26 + 10 * (kid.toNat - 2)) 64) := by
  unfold bobPqskTerm?
  by_cases h1 : kid = 1#32
  · subst h1
    simp [eq_comm]
  · simp only [h1, ↓reduceIte, false_and, false_or]
    by_cases h2 : 2 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1
    · simp [h2, eq_comm]
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨hge, hle, _⟩
      exact h2 ⟨hge, hle⟩

private theorem keygenOpkSec?_eq_some_iff {coins : HwBytes} {n : Nat} {opkId : BitVec 32} {sk : HwBytes} :
    keygenOpkSec? coins n opkId = some sk ↔
      1 ≤ opkId.toNat ∧ opkId.toNat ≤ n ∧ sk = keygenOpkSec coins (opkId.toNat - 1) := by
  unfold keygenOpkSec?
  by_cases h : 1 ≤ opkId.toNat ∧ opkId.toNat ≤ n
  · simp [h, eq_comm]
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨hge, hle, _⟩
    exact h ⟨hge, hle⟩

private theorem bobOpkTerm?_eq_some_iff {ks : KeygenSetup} {opkId : BitVec 32} {t : DY.Bytes} :
    bobOpkTerm? ks opkId = some t ↔ 1 ≤ opkId.toNat ∧ opkId.toNat ≤ ks.nB ∧
        t = randTerm (22 + 10 * (opkId.toNat - 1)) 32 := by
  unfold bobOpkTerm?
  by_cases h : 1 ≤ opkId.toNat ∧ opkId.toNat ≤ ks.nB
  · simp [h, eq_comm]
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨hge, hle, _⟩
    exact h ⟨hge, hle⟩

private theorem keygenKyberSeed?_mem_allKeygenKemSeeds {ks : KeygenSetup} {kid : BitVec 32}
    {seed : HwBytes} (h : keygenKyberSeed? ks.coinsB ks.nB kid = some seed) :
    seed ∈ allKeygenKemSeeds ks := by
  unfold allKeygenKemSeeds partyKemSeeds
  rw [List.mem_append]
  right
  rw [keygenKyberSeed?_eq_some_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨hge, hle, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kid.toNat - 2, List.mem_range.mpr (by omega), rfl⟩)

private theorem ks_fresh_ikA (ks : KeygenSetup) : ks.fresh 0 32 = keygenIkSec ks.coinsA := rfl
private theorem ks_fresh_ikB (ks : KeygenSetup) : ks.fresh 5 32 = keygenIkSec ks.coinsB := rfl
private theorem ks_fresh_spkB (ks : KeygenSetup) : ks.fresh 10 32 = keygenSpkSec ks.coinsB := rfl
private theorem ks_fresh_lrKyberB (ks : KeygenSetup) : ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB := rfl

private theorem ks_fresh_opkB (ks : KeygenSetup) {k : Nat} (hk : k < ks.nB) :
    ks.fresh (22 + 10 * k) 32 = keygenOpkSec ks.coinsB k := by
  unfold KeygenSetup.fresh
  have h2 : 22 + 10 * k ≠ 5 := by omega
  have h3 : 22 + 10 * k ≠ 10 := by omega
  have h4 : 22 + 10 * k ≠ 11 := by omega
  have h5 : 22 + 10 * k ≠ 16 := by omega
  have h6 : 22 + 10 * k ≠ 17 := by omega
  have hlt : 22 + 10 * k < 22 + 10 * ks.nB := by omega
  have hsub : 22 + 10 * k - 22 = 10 * k := by omega
  have hdiv : 10 * k / 10 = k := by omega
  have hmod : 10 * k % 10 = 0 := by omega
  simp [h2, h3, h4, h5, h6, hlt, hsub, hdiv, hmod]

private theorem ks_fresh_otKyberB (ks : KeygenSetup) {k : Nat} (hk : k < ks.nB) :
    ks.fresh (26 + 10 * k) 64 = keygenOtKyberSeed ks.coinsB k := by
  unfold KeygenSetup.fresh
  have h2 : 26 + 10 * k ≠ 5 := by omega
  have h3 : 26 + 10 * k ≠ 10 := by omega
  have h4 : 26 + 10 * k ≠ 11 := by omega
  have h5 : 26 + 10 * k ≠ 16 := by omega
  have h6 : 26 + 10 * k ≠ 17 := by omega
  have hlt : 26 + 10 * k < 22 + 10 * ks.nB := by omega
  have hsub : 26 + 10 * k - 22 = 10 * k + 4 := by omega
  have hdiv : (10 * k + 4) / 10 = k := by omega
  have hmod : (10 * k + 4) % 10 = 4 := by omega
  simp [h2, h3, h4, h5, h6, hlt, hsub, hdiv, hmod]

/-- Exact `BobKeyHandles` in `setupTraceN ks` for Bob's `(kpkId, opkId)` pair:
`ik := 9`, `spk := 13`, `pqspk := 19` for `kpkId = 1` else `29 + 10 * (kpkId.toNat - 2)`,
and `opk := opkId.map (24 + 10 * (·.toNat - 1))`. -/
@[expose] def bobKeyHandlesOf (kpkId : BitVec 32) (opkId : Option (BitVec 32)) : BobKeyHandles where
  ik := 9
  spk := 13
  pqspk := if kpkId = 1#32 then 19 else 29 + 10 * (kpkId.toNat - 2)
  opk := opkId.map fun j => 24 + 10 * (j.toNat - 1)

private theorem at?_append_of_some {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2} (h : (tr.at? i : Option E2) = some e2) :
    ((tr.append e1).at? i : Option E2) = some e2 := by
  have hi : i < tr.length := by by_contra hge; simp [Trace.at?, hge] at h
  rw [at?_append_of_lt tr e1 hi]; exact h

private theorem trace_at?_of_le {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} {e : E} (h : (tr₁.at? i : Option E) = some e) :
    (tr₂.at? i : Option E) = some e := by
  have h' := Trace.at?_le (EntryT := E) tr₁ tr₂ i hle; rwa [h] at h'

/-- Complete Bob entry, pubkey-network, and random-draw layout of `setupTraceN ks` for
arbitrary `0 ≤ nA, nB ≤ 100`, projected from `SlotEnv.setupTraceN_full_layout`. -/
private theorem setupTraceN_bob_layout (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (setupTraceN ks).at? 0 = some (RndE 32) ∧
    (setupTraceN ks).at? 1 = some (EvE (.IdentityRegistered ks.alice (DY.DiffieHellman.dhPk (randTerm 0 32))
        (DY.Signature.vk (randTerm 0 32)) true)) ∧
    (setupTraceN ks).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) ∧
    (setupTraceN ks).at? 5 = some (RndE 32) ∧
    (setupTraceN ks).at? 6 = some (EvE (.IdentityRegistered ks.bob (DY.DiffieHellman.dhPk (randTerm 5 32))
        (DY.Signature.vk (randTerm 5 32)) true)) ∧
    (setupTraceN ks).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) ∧
    (setupTraceN ks).at? 9 = some (StE ks.bob { kind := .identity, sk := randTerm 5 32 }) ∧
    (setupTraceN ks).at? 10 = some (RndE 32) ∧
    (setupTraceN ks).at? 13 = some (StE ks.bob { kind := .signedPrekey, sk := randTerm 10 32 }) ∧
    (setupTraceN ks).at? 16 = some (RndE 64) ∧
    (setupTraceN ks).at? 19 = some (StE ks.bob { kind := .pqPrekey, sk := randTerm 16 64 }) ∧
    (setupTraceN ks).at? 20 = some (NetE (DY.PQKem.kemPk (randTerm 16 64))) ∧
    (∀ idx, idx < ks.nB → (setupTraceN ks).at? (22 + 10 * idx) = some (RndE 32) ∧
      (setupTraceN ks).at? (24 + 10 * idx) =
        some (StE ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * idx) 32 }) ∧
      (setupTraceN ks).at? (26 + 10 * idx) = some (RndE 64) ∧
      (setupTraceN ks).at? (29 + 10 * idx) =
        some (StE ks.bob { kind := .pqPrekey, sk := randTerm (26 + 10 * idx) 64 }) ∧
      (setupTraceN ks).at? (30 + 10 * idx) = some (NetE (DY.PQKem.kemPk (randTerm (26 + 10 * idx) 64)))) := by
  have L := Symbolic.Proofs.Keygen.SlotEnv.setupTraceN_full_layout ks hwf
  exact ⟨L.rnd_ikA, L.ev_ikA, L.net_ikA, L.rnd_ikB, L.ev_ikB, L.net_ikB, L.st_ikB,
    L.rnd_spkB, L.st_spkB, L.rnd_lrB, L.st_lrB, L.net_lrB, fun idx hidx => by
      obtain ⟨h1, h2, _, h4, _, h6, h7, _⟩ := L.bob_pairs idx hidx
      exact ⟨h1, h2, h4, h6, h7⟩⟩

private theorem mem_setupRandomsAtN_of_at? (ks : KeygenSetup) {i n : Nat}
    (hat : (setupTraceN ks).at? i = some (RndE n)) :
    (i, n) ∈ setupRandomsAtN ks :=
  Symbolic.Proofs.Keygen.SlotEnv.mem_setupRandomsAtN_of_at? hat

theorem setupRandomsAtN_bob_mem (ks : KeygenSetup) (hwf : KeygenSetupWF ks) : (0, 32) ∈ setupRandomsAtN ks ∧
    (5, 32) ∈ setupRandomsAtN ks ∧
    (10, 32) ∈ setupRandomsAtN ks ∧
    (16, 64) ∈ setupRandomsAtN ks ∧
    (∀ idx, idx < ks.nB → (22 + 10 * idx, 32) ∈ setupRandomsAtN ks ∧ (26 + 10 * idx, 64) ∈ setupRandomsAtN ks) := by
  obtain ⟨h0, _, _, h5, _, _, _, h10, _, h16, _, _, hot⟩ := setupTraceN_bob_layout ks hwf
  refine ⟨mem_setupRandomsAtN_of_at? ks h0, mem_setupRandomsAtN_of_at? ks h5,
    mem_setupRandomsAtN_of_at? ks h10, mem_setupRandomsAtN_of_at? ks h16, fun idx hidx => ?_⟩
  obtain ⟨h22, _, h26, _, _⟩ := hot idx hidx
  exact ⟨mem_setupRandomsAtN_of_at? ks h22, mem_setupRandomsAtN_of_at? ks h26⟩

/-- On any extension `tr ≥ setupTraceN ks`, `bobKeyHandlesOf kpkId opkId` resolves all 5 handle
obligations of `Symbolic.Swarm.CREF.Runs.bobStart` (`ik`, `spk`, `pqspk`, `StOpt`, `regA = 1`)
and matches `bobOpkPk`. -/
private theorem bobKeyHandlesOf_resolves {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {tr : ExecTrace} (hle : setupTraceN ks ≤ tr)
    {kpkId : BitVec 32} {pqsk : DY.Bytes} (hpq : bobPqskTerm? ks kpkId = some pqsk)
    {opkId : Option (BitVec 32)} {opk : Option DY.Bytes} (hopk : (opkId = none ∧ opk = none) ∨
      ∃ j o, opkId = some j ∧ bobOpkTerm? ks j = some o ∧ opk = some o) :
    let kh := bobKeyHandlesOf kpkId opkId
    tr.at? kh.ik = some (StE ks.bob { kind := .identity, sk := randTerm 5 32 }) ∧
    tr.at? kh.spk = some (StE ks.bob { kind := .signedPrekey, sk := randTerm 10 32 }) ∧
    tr.at? kh.pqspk = some (StE ks.bob { kind := .pqPrekey, sk := pqsk }) ∧
    StOpt tr ks.bob kh.opk opk ∧
    tr.at? 1 = some (EvE (.IdentityRegistered ks.alice (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true)) ∧
    DY.Libsignal.Composed.Refinement.bobOpkPk ks.bob kh tr = opk.map DY.DiffieHellman.dhPk := by
  obtain ⟨_, h1, _, _, _, _, h9, _, h13, _, h19, _, hot⟩ := setupTraceN_bob_layout ks hwf
  have hst_pq : tr.at? (bobKeyHandlesOf kpkId opkId).pqspk = some (StE ks.bob { kind := .pqPrekey, sk := pqsk }) := by
    rw [bobPqskTerm?_eq_some_iff] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨hge, hle_n, rfl⟩
    · simp only [bobKeyHandlesOf, ↓reduceIte]
      exact trace_at?_of_le hle h19
    · have hne1 : kpkId ≠ 1#32 := by
        intro h; subst h; simp at hge
      simp only [bobKeyHandlesOf, hne1, ↓reduceIte]
      exact trace_at?_of_le hle (hot (kpkId.toNat - 2) (by omega)).2.2.2.1
  have hst_opk : StOpt tr ks.bob (bobKeyHandlesOf kpkId opkId).opk opk := by
    rcases hopk with ⟨rfl, rfl⟩ | ⟨j, o, rfl, hj, rfl⟩
    · trivial
    · rw [bobOpkTerm?_eq_some_iff] at hj
      rcases hj with ⟨hge, hle_n, rfl⟩
      exact trace_at?_of_le hle (hot (j.toNat - 1) (by omega)).2.1
  exact ⟨trace_at?_of_le hle h9, trace_at?_of_le hle h13, hst_pq, hst_opk,
    trace_at?_of_le hle h1, bobOpkPk_eq tr ks.bob _ opk hst_opk⟩

/-! ## 2. Multi-Key `gamma` Concretization, `bobTrialsKeygen`, and Clamped `.leakPq` -/

private theorem gamma_randTerm_of_setup {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {ts n : Nat} (hn : n ≠ 0) (hmem : (ts, n) ∈ setupRandomsAtN ks) :
    gamma interp S g (randTerm ts n) = ks.fresh ts n := by
  unfold gamma randTerm
  rw [gamma'_pack_random]
  simp only [concretizeRandom, hn, ↓reduceIte, node]
  exact hsetup.1 (ts, n) hmem

theorem gamma_bobPqskTerm?_eq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed : HwBytes} (hterm : bobPqskTerm? ks kid = some pqskTerm)
    (hseed : keygenKyberSeed? ks.coinsB ks.nB kid = some seed) :
    gamma interp S g pqskTerm = seed := by
  have hmems := setupRandomsAtN_bob_mem ks hwf
  rw [bobPqskTerm?_eq_some_iff] at hterm
  rw [keygenKyberSeed?_eq_some_iff] at hseed
  rcases hterm with ⟨rfl, rfl⟩ | ⟨hge, hle, rfl⟩
  · rcases hseed with ⟨_, rfl⟩ | ⟨hge', _, _⟩
    · rw [gamma_randTerm_of_setup hsetup (by decide) hmems.2.2.2.1, ks_fresh_lrKyberB]
    · simp at hge'
  · rcases hseed with ⟨h1, _⟩ | ⟨_, _, rfl⟩
    · subst h1; simp at hge
    · rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 _ (by omega)).2, ks_fresh_otKyberB ks (by omega)]

theorem gamma_bobOpkTerm?_eq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {opkId : BitVec 32} {opkTerm : DY.Bytes} {sk : HwBytes} (hterm : bobOpkTerm? ks opkId = some opkTerm)
    (hsk : keygenOpkSec? ks.coinsB ks.nB opkId = some sk) :
    gamma interp S g opkTerm = sk := by
  have hmems := setupRandomsAtN_bob_mem ks hwf
  rw [bobOpkTerm?_eq_some_iff] at hterm
  rw [keygenOpkSec?_eq_some_iff] at hsk
  rcases hterm with ⟨hge, hle, rfl⟩
  rcases hsk with ⟨_, _, rfl⟩
  rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 _ (by omega)).1, ks_fresh_opkB ks (by omega)]

/-- Multi-key generalization of `IC13_Stage1Kyber.gamma_bobKemShare` across all `1 + ks.nB` Bob
Kyber pre-keys (`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time). -/
theorem gamma_bobKemShareN {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : PreKeyFields} {x : PreKeyRepKg} {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed : HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g p x) (hkid : p.kyberPreKeyId = some kid)
    (hterm : bobPqskTerm? ks kid = some pqskTerm) (hseed : keygenKyberSeed? ks.coinsB ks.nB kid = some seed)
    (hct_p : p.kyberCiphertext = some (kyberKey (gamma interp S g x.ct)))
    (hct_len : (gamma interp S g x.ct).length = 1568) :
    gamma interp S g ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD (DY.PQKem.kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol [(kyber1024KeyPair seed).2, gamma interp S g x.ct]).getD [] := by
  have hseed_mem : seed ∈ allKeygenKemSeeds ks := keygenKyberSeed?_mem_allKeygenKemSeeds hseed
  have hg_pqsk : gamma interp S g pqskTerm = seed := gamma_bobPqskTerm?_eq hwf hsetup hterm hseed
  have hpk_gamma : gamma interp S g (DY.PQKem.kemPk pqskTerm) = (kyber1024KeyPair seed).1 := by
    rw [gamma_kemPk_eq, hg_pqsk]
    exact (hsetup.2 seed hseed_mem).1
  cases hdec : errToOption (DY.PQKem.kemDecap pqskTerm x.ct) with
  | none =>
    dsimp only [Option.getD]
    rw [gamma_kemRejKey_eq, hg_pqsk]
    exact (hsetup.2 seed hseed_mem).2 _ hct_len
  | some ss =>
    dsimp only [Option.getD]
    obtain ⟨eTerm, hct_eq, hss_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hdec
    have hct_gamma : (if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).take 1568
         else []) = gamma interp S g x.ct := by
      conv_rhs => rw [hct_eq, gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss = if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).drop 1568
        else [] := by
      rw [hss_eq, gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_cases h32 : (gamma interp S g eTerm).length = 32
      · exact h32
      · simp only [h32, ↓reduceIte] at hct_gamma
        rw [← hct_gamma] at hct_len
        simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    have henc : (interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).map
          (fun out => (out.take 1568, out.drop 1568)) =
        some (gamma interp S g x.ct, gamma interp S g ss) := by
      cases hout : interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm] with
      | none =>
        rw [hout] at hct_gamma
        simp at hct_gamma
        rw [hct_gamma] at hct_len
        simp at hct_len
      | some out =>
        rw [hout] at hct_gamma hss_gamma
        dsimp only [Option.getD] at hct_gamma hss_gamma
        rw [← hct_gamma, hss_gamma]
        rfl
    have hdec_eq : interp kyberDecapsSymbol [(kyber1024KeyPair seed).2, gamma interp S g x.ct] =
        some (gamma interp S g ss) := by
      refine Classical.byContradiction fun hne => hnkm ?_
      exact ⟨kid, pqskTerm, seed, eTerm, gamma interp S g x.ct, gamma interp S g ss,
        hkid, hterm, hseed, hct_eq, he_len, hct_p, henc, hne⟩
    rw [hdec_eq]

theorem kyberMismatchOnKeygen_congr_ct {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x y : PreKeyRepKg} (h : x.ct = y.ct) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g p x ↔ KyberMismatchOnKeygen interp kemKeyGen ks S g p y := by
  unfold KyberMismatchOnKeygen
  rw [h]

@[expose] def bobOpkKg? (ks : KeygenSetup) (p : PreKeyFields) : Option (Option DY.Bytes) := match p.preKeyId with
  | none => some none
  | some id => (bobOpkTerm? ks id).map some

@[expose] def bobPqskKg? (ks : KeygenSetup) (p : PreKeyFields) : Option DY.Bytes :=
  p.kyberPreKeyId.bind (bobPqskTerm? ks)

@[expose] def bobTrialGuardKg (ks : KeygenSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRepKg) (msg : TRSignalMsg) (opk : Option DY.Bytes) : Bool :=
  let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
  let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
  decide (DY.X25519.leValue ekBytes < DY.X25519.p25519) && !DY.X25519.isLowOrderKey ekBytes &&
    !DY.Libsignal.PQXDH.x25519LowOrder x.ek &&
    decide (msg.version = messageVersion) &&
    !DY.X25519.isLowOrderKey rkBytes &&
    !DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey &&
    opk.all fun s => !opkUsedB tr ks.bob (DY.DiffieHellman.dhPk s)

@[expose] def bobHandshakeKeysKg (pqsk : DY.Bytes) (opk : Option DY.Bytes) (x : PreKeyRepKg) :
    HandshakeKeys :=
  let ikA := DY.DiffieHellman.dhPk (randTerm 0 32)
  let ikB := randTerm 5 32
  let spk := randTerm 10 32
  let ss := (errToOption (DY.PQKem.kemDecap pqsk x.ct)).getD (DY.PQKem.kemRejKey pqsk x.ct)
  pqxdhKdf (pqxdhIkm (agree ikA spk) (agree x.ek ikB) (agree x.ek spk) (opk.map (agree x.ek ·)) ss)

@[expose] def bobInitChainKg (keys : HandshakeKeys) (msg : TRSignalMsg) : RecvChain :=
  { ratchetKey := msg.ratchetKey,
    chainKey := (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2,
    index := 0, rIdx := 2 }

theorem bobTrialsKeygen_some_some {ks : KeygenSetup} {tr : ExecTrace} {p : PreKeyFields}
    {x : PreKeyRepKg} {msg : TRSignalMsg} {opk : Option DY.Bytes} {pqsk seed : DY.Bytes} {c' : RecvChain}
    (hopk : bobOpkKg? ks p = some opk) (hpq : bobPqskKg? ks p = some pqsk)
    (hguard : bobTrialGuardKg ks tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqsk opk x) msg) msg.counter = some (seed, c')) :
    let keys := bobHandshakeKeysKg pqsk opk x
    let c := bobInitChainKg keys msg
    let own := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A)
      msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
    bobTrialsKeygen ks tr p x msg =
      [{ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)),
         myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)),
         extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
         ownSalts := own, seed? := some seed }] := by
  unfold bobTrialsKeygen
  change (match bobOpkKg? ks p, bobPqskKg? ks p with
    | some opk0, some pqsk0 =>
      if !bobTrialGuardKg ks tr p x msg opk0 then ([] : List TrialCtxKg)
      else
        let keys := bobHandshakeKeysKg pqsk0 opk0 x
        let c := bobInitChainKg keys msg
        let peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))
        let myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))
        match consumeMessageKey c msg.counter with
        | none => [TrialCtxKg.mk peerIk myIk [keys.rk, keys.ck, keys.pqr, c.chainKey] [] none]
        | some (s, c') =>
          let own := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A)
            msg.pqRatchet (preKeySpqrIndex p)).map (fun y : DY.Bytes × DY.Bytes => y.2)).toList
          [TrialCtxKg.mk peerIk myIk
            ([keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter)
            own (some s)]
    | _, _ => []) = _
  rw [hopk, hpq]
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hcmk]

theorem computeMac_mem_bobTrialTermsKg {ks : KeygenSetup} {tr : ExecTrace} {salts : List DY.Bytes}
    {p : PreKeyFields} {x : PreKeyRepKg} {msg : TRSignalMsg}
    {opk : Option DY.Bytes} {pqsk seed salt : DY.Bytes} {c' : RecvChain} (hopk : bobOpkKg? ks p = some opk)
    (hpq : bobPqskKg? ks p = some pqsk) (hguard : bobTrialGuardKg ks tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqsk opk x) msg) msg.counter = some (seed, c'))
    (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∈
      (bobTrialsKeygen ks tr p x msg).flatMap (trialTermsKg salts msg) := by
  rw [bobTrialsKeygen_some_some hopk hpq hguard hcmk]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg, List.mem_append, List.mem_flatMap]
  right
  exact ⟨salt, hsalt, by simp⟩

/-! ## 3. Multi-Key Bob Pre-Key Coupling Seam (`BobKeyStoreInvN`, `BobRecvStepInvN`, `BobPrekeyRecvContract`) -/

/-- Minimal address-agnostic Bob key-store invariant (8 pure `PqParty` fields, omitting
`session_reach`, `dir_read_equiv`, and `public_matches`) so both `PqPartyInvN.PartyInvN` and
address-parametric `SlotEnv.PartyInvFor` / `PqBobInvFor` project to it in 1 line. -/
structure BobKeyStoreInvN (interp : ExternInterpretation) (ks : KeygenSetup)
    (accepted : List HwBytes) (st : PqParty) : Prop where
  me_eq : st.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), keygenRegId ks.coinsB⟩
  peerId_eq : st.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩
  signed_eq :
    let spkSec := keygenSpkSec ks.coinsB
    let spkSig := realXeddsaSignSym (keygenIkSec ks.coinsB) (keygenSpkNonce ks.coinsB)
      (0x05#8 :: pubBytes interp spkSec)
    st.signed = [(1#32, ⟨toByteVec 32 spkSec, toByteVec 64 spkSig, 0#64⟩)]
  oneTime_len : st.oneTime.length = ks.nB
  oneTime_entries : ∀ k, k < ks.nB →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len : st.kyberOneTime.length = ks.nB
  kyberOneTime_entries : ∀ k, k < ks.nB → st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB k)
            (keygenOtKyberNonce ks.coinsB k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv : ∃ seen, st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
          (keygenLrKyberNonce ks.coinsB), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (∀ bk : HwBytes, bk ∈ accepted ↔ ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)

private theorem peerId_eq_of_trusts_bobKeyStore {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {st : PqParty} {k : IdentityKey}
    (hinv : BobKeyStoreInvN interp ks accepted st) (ht : st.trusts k = true) :
    some k = st.peerId := by
  rw [hinv.peerId_eq]
  unfold CryptoVerification.SignalSession.PqParty.trusts at ht
  rw [hinv.peerId_eq] at ht
  exact congrArg some (of_decide_eq_true ht).symm

private theorem mem_of_lookup_eq_some_kg {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {val : α} (hlk : List.lookup id l = some val) : (id, val) ∈ l := by
  induction l with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at hlk
    cases h : id == k
    · simp only [h] at hlk
      exact List.mem_cons_of_mem _ (ih hlk)
    · simp only [h, Option.some.injEq] at hlk
      subst hlk; rw [beq_iff_eq.mp h]; exact List.mem_cons_self

private theorem list_lookup_indexed_some_inv_kg {α : Type} {l : List (BitVec 32 × α)}
    {base n : Nat} (hlen : l.length = n) (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v))
    {id : BitVec 32} {val : α} (hlk : List.lookup id l = some val) :
    ∃ k, k < n ∧ id = BitVec.ofNat 32 (k + base) ∧ l[k]? = some (id, val) := by
  have hmem := mem_of_lookup_eq_some_kg hlk
  obtain ⟨k, hk_len, hk_eq⟩ := List.getElem_of_mem hmem
  have hk : k < n := hlen ▸ hk_len
  have hget : l[k]? = some (id, val) := by rw [List.getElem?_eq_getElem hk_len, hk_eq]
  obtain ⟨v, hv⟩ := hent k hk
  rw [hget] at hv
  have hid : id = BitVec.ofNat 32 (k + base) := (Prod.mk.inj (Option.some.inj hv)).1
  exact ⟨k, hk, hid, hget⟩

private theorem djbKey_inj_kg {v w : List.Vector (BitVec 8) 32} (h : djbKey v = djbKey w) : v = w :=
  Subtype.ext (List.cons.inj h).2

private theorem preKeysNamedBy_of_bobKeyStore {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {st : PqParty} (h : BobKeyStoreInvN interp ks accepted st)
    {m : PreKeyMessageFields} {k : ResponderPreKeySecrets} (hk : preKeysNamedBy st m = some k) :
    m.spkId = 1#32 ∧ k.spkId = 1#32 ∧ k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB) ∧
    ((m.kpkId = 1#32 ∧ k.kpkId = 1#32 ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).sec) ∨
     (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ k.kpkId = BitVec.ofNat 32 (idx + 2) ∧
      st.kyberOneTime[idx]? = some (BitVec.ofNat 32 (idx + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
            (keygenOtKyberNonce ks.coinsB idx))) ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).sec)) ∧
    ((m.opkId = none ∧ k.opk = none) ∨ (∃ idx, idx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (idx + 1)) ∧
      st.oneTime[idx]? = some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB idx))) ∧
      k.opk = some (BitVec.ofNat 32 (idx + 1), toByteVec 32 (keygenOpkSec ks.coinsB idx)))) := by
  obtain ⟨seen, hklr, _, _⟩ := h.kyberLastResort_inv
  unfold preKeysNamedBy at hk
  rw [h.signed_eq] at hk
  simp only [List.lookup] at hk
  cases hsp : m.spkId == 1#32
  · simp [hsp] at hk
  · have hsp_eq : m.spkId = 1#32 := eq_of_beq hsp
    simp only [hsp] at hk
    split at hk
    · cases hk
    · rename_i kyber hky_eq
      have hky_cases : (m.kpkId = 1#32 ∧
            kyber = expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
              (keygenLrKyberNonce ks.coinsB)) ∨
          (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ st.kyberOneTime[idx]? =
              some (BitVec.ofNat 32 (idx + 2),
                some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
                  (keygenOtKyberNonce ks.coinsB idx))) ∧
            kyber = expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
              (keygenOtKyberNonce ks.coinsB idx)) := by
        cases hlk : List.lookup m.kpkId st.kyberOneTime with
        | some opt =>
          cases opt with
          | some ky =>
            rw [hlk] at hky_eq
            rcases Option.some.inj hky_eq with rfl
            obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 2) h.kyberOneTime_len
              (fun i hi => by rcases h.kyberOneTime_entries i hi with h1 | h2 <;> exact ⟨_, by assumption⟩)
              hlk
            rcases h.kyberOneTime_entries idx hidx with hsome | hnone
            · rw [hkpk_eq] at hget
              rw [hget] at hsome
              have hky_eq' : ky = expectedKyberKey (keygenIkSec ks.coinsB)
                  (keygenOtKyberSeed ks.coinsB idx) (keygenOtKyberNonce ks.coinsB idx) :=
                Option.some.inj (Prod.mk.inj (Option.some.inj hsome)).2
              exact Or.inr ⟨idx, hidx, hkpk_eq, hky_eq' ▸ hget, hky_eq'⟩
            · rw [hkpk_eq] at hget; rw [hget] at hnone
              have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this
          | none =>
            rw [hlk, hklr] at hky_eq
            simp only [List.lookup] at hky_eq
            cases hkp : m.kpkId == 1#32
            · simp [hkp] at hky_eq
            · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
              simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
              exact Or.inl ⟨hkp_eq, hky_eq.symm⟩
        | none =>
          rw [hlk, hklr] at hky_eq
          simp only [List.lookup] at hky_eq
          cases hkp : m.kpkId == 1#32
          · simp [hkp] at hky_eq
          · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
            simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
            exact Or.inl ⟨hkp_eq, hky_eq.symm⟩
      cases hop : m.opkId with
      | none =>
        rw [hop] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        refine ⟨hsp_eq, hsp_eq, rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
        rcases hky_cases with ⟨h1, rfl⟩ | ⟨idx, hidx, h2, hget, rfl⟩
        · exact Or.inl ⟨h1, h1, rfl, rfl⟩
        · exact Or.inr ⟨idx, hidx, h2, h2, hget, rfl, rfl⟩
      | some j =>
        rw [hop] at hk
        dsimp only at hk
        cases hlk_o : List.lookup j st.oneTime with
        | none => rw [hlk_o] at hk; cases hk
        | some opt =>
          cases opt with
          | none => rw [hlk_o] at hk; cases hk
          | some sk =>
            rw [hlk_o] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            subst hk
            obtain ⟨idx, hidx, hj_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 1) h.oneTime_len
              (fun i hi => by rcases h.oneTime_entries i hi with h1 | h2 <;> exact ⟨_, by assumption⟩)
              hlk_o
            rcases h.oneTime_entries idx hidx with hsome | hnone
            · rw [hj_eq] at hget; rw [hget] at hsome
              have hsk_eq : sk = toByteVec 32 (keygenOpkSec ks.coinsB idx) :=
                Option.some.inj (Prod.mk.inj (Option.some.inj hsome)).2
              refine ⟨hsp_eq, hsp_eq, rfl, ?_,
                Or.inr ⟨idx, hidx, congrArg some hj_eq, hsk_eq ▸ hget, by rw [hj_eq, hsk_eq]⟩⟩
              rcases hky_cases with ⟨h1, rfl⟩ | ⟨kidx, hkidx, h2, hget2, rfl⟩
              · exact Or.inl ⟨h1, h1, rfl, rfl⟩
              · exact Or.inr ⟨kidx, hkidx, h2, h2, hget2, rfl, rfl⟩
            · rw [hj_eq] at hget; rw [hget] at hnone
              have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this

private theorem markKyberUsed_of_bobKeyStore {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {st st1 : PqParty} (h : BobKeyStoreInvN interp ks accepted st)
    {m : PreKeyMessageFields} (hspk : m.spkId = 1#32) (hmk : markKyberUsed st m = some st1) :
    (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ st.kyberOneTime[idx]? =
          some (BitVec.ofNat 32 (idx + 2),
            some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
              (keygenOtKyberNonce ks.coinsB idx)))) ∨
    (m.kpkId = 1#32 ∧ djbKey m.baseKey ∉ accepted) := by
  obtain ⟨seen₀, hklr, _, hseen_acc⟩ := h.kyberLastResort_inv
  unfold markKyberUsed at hmk
  cases hlk : List.lookup m.kpkId st.kyberOneTime with
  | some opt =>
    cases opt with
    | some ky =>
      obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 2) h.kyberOneTime_len
        (fun i hi => by rcases h.kyberOneTime_entries i hi with h1 | h2 <;> exact ⟨_, by assumption⟩)
        hlk
      rcases h.kyberOneTime_entries idx hidx with hsome | hnone
      · exact Or.inl ⟨idx, hidx, hkpk_eq, hsome⟩
      · rw [hkpk_eq] at hget; rw [hget] at hnone
        have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this
    | none =>
      rw [hlk, hklr] at hmk
      simp only [List.lookup] at hmk
      cases hkp : m.kpkId == 1#32
      · simp [hkp] at hmk
      · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
        simp only [hkp, hspk] at hmk
        split_ifs at hmk with hover
        have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
        refine Or.inr ⟨hkp_eq, fun hm => ?_⟩
        obtain ⟨v, hv, hvs⟩ := (hseen_acc (djbKey m.baseKey)).mp hm
        exact hmem_seen (djbKey_inj_kg hv ▸ hvs)
  | none =>
    rw [hlk, hklr] at hmk
    simp only [List.lookup] at hmk
    cases hkp : m.kpkId == 1#32
    · simp [hkp] at hmk
    · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
      simp only [hkp, hspk] at hmk
      split_ifs at hmk with hover
      have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
      refine Or.inr ⟨hkp_eq, fun hm => ?_⟩
      obtain ⟨v, hv, hvs⟩ := (hseen_acc (djbKey m.baseKey)).mp hm
      exact hmem_seen (djbKey_inj_kg hv ▸ hvs)

/-- Coupling invariant between Bob's on-disk pre-key store (`stB`, `accepted`) and every clean
explained prefix `(g', ss', vis')` of `evs₁`:
1. Every last-resort (`kpkId = 1`) `BobDone` base key in `runTraceN ks ss'` is logged in `accepted`;
2. Every unused one-time Kyber pre-key slot `kidx < ks.nB` (`kpkId = kidx + 2`) has not appeared
   in `bobDonePqPksKg (runTraceN ks ss')`;
3. Every unused one-time X25519 pre-key slot `oidx < ks.nB` (`opkId = oidx + 1`) satisfies
   `opkUsedB (runTraceN ks ss') ks.bob (dhPk (randTerm (22 + 10 * oidx) 32)) = false`. -/
structure BobRecvStepInvN {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (S : OpaqueSymbolSemantics) (stB : PqParty) (accepted : List HwBytes) (evs₁ : List CliEventKg) : Prop where
  lr_baseKeys_in_accepted : ∀ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ ek ∈ bobDoneLrBaseKeysKg (runTraceN ks ss'), ecKey (gamma interp S g' ek) ∈ accepted
  ot_kyber_fresh_of_unused : ∀ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ kidx, kidx < ks.nB → (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
        DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ∉ bobDonePqPksKg (runTraceN ks ss')
  opk_unused_of_present : ∀ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ oidx, oidx < ks.nB → (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
        opkUsedB (runTraceN ks ss') ks.bob (DY.DiffieHellman.dhPk (randTerm (22 + 10 * oidx) 32)) = false

/-- Post-boot functional-correctness contract for a non-promote Bob pre-key `recv` call `c`
exiting with `(code, out)` against Bob's pre-key store `stB` (discharged in `SlotRecvNo` from
address-parametric `PostBootCliCorrectFor` + `pqRecvPrekeyModelFor` + `NoMatchSessionFilePureFor`). -/
structure BobPrekeyRecvContract (stB : PqParty) (c : CliCallKg) (code : Nat) (out : HwBytes) : Prop where
  exit_zero_model : code = 0 → ∃ (body : HwBytes) (q : PreKeyFields) (m : PreKeyMessageFields)
      (k : ResponderPreKeySecrets) (dk : SignalPqxdh.DRKey)
      (st1 : PqParty) (expected : Option HwBytes)
      (st_dec : SessionState HwBytes) (X : UnreachedPqxdhPrimitives),
      c.stdin = wirePrekey :: body ∧
      parsePreKey body = some q ∧
      q.version = 4 ∧
      m.inner = q.message ∧
      q.preKeyId = m.opkId ∧
      q.signedPreKeyId = m.spkId ∧
      q.kyberPreKeyId = some m.kpkId ∧
      q.kyberCiphertext = some (kyberKey m.kyberCt.toList) ∧
      q.baseKey.take 33 = djbKey m.baseKey ∧
      q.identityKey.take 33 = djbKey m.idPub ∧
      SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner ∧
      stB.trusts ⟨⟨m.idPub⟩⟩ = true ∧
      preKeysNamedBy stB m = some k ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
        q.inner .preKey (bytesToKey32 c.coins)
        (initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
          ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
          (bytesToKey32 (ofU8 dk.rootKey))
          (bytesToKey32 (ofU8 dk.chainKey))
          (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok out, st_dec) ∧
      markKyberUsed stB m = some st1

/-- Multi-key `FreshKyberPreKeyOnKg` witness derived from `BobKeyStoreInvN`, `markKyberUsed`, and
`BobRecvStepInvN` (dispatching `kpkId = 1` replay log vs `kpkId ∈ 2..=ks.nB+1` one-time slot). -/
theorem freshKyberPreKeyOnKg_of_bobKeyStore {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics} {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB st1 : PqParty} {m : PreKeyMessageFields} {q : PreKeyFields} (hB : BobKeyStoreInvN interp ks accepted stB)
    (hstepInv : BobRecvStepInvN interp ks kb S stB accepted evs₁) (hspk : m.spkId = 1#32)
    (hkpk_q : q.kyberPreKeyId = some m.kpkId) (hbk_q : q.baseKey.take 33 = djbKey m.baseKey)
    (hmk : markKyberUsed stB m = some st1) {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁) :
    FreshKyberPreKeyOnKg interp ks S g' (runTraceN ks ss') q := by
  have mk_cases := markKyberUsed_of_bobKeyStore hB hspk hmk
  unfold FreshKyberPreKeyOnKg
  rw [hkpk_q]
  rcases mk_cases with ⟨kidx, hkidx, hkpk_eq, hkot_some⟩ | ⟨hkpk1, hfresh⟩
  · have hne1 : BitVec.ofNat 32 (kidx + 2) ≠ 1#32 := by
      intro h
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)] at h1
      simp at h1
    dsimp only
    rw [hkpk_eq]
    simp only [hne1, ↓reduceIte, bobPqskTerm?_ot ks hwf.2.2.2.1 hkidx]
    exact hstepInv.ot_kyber_fresh_of_unused g' ss' vis' hex' hnrc' kidx hkidx ⟨_, hkot_some⟩
  · simp only [hkpk1, ↓reduceIte]
    intro ek hek heq
    have hmem := hstepInv.lr_baseKeys_in_accepted g' ss' vis' hex' hnrc' ek hek
    rw [← heq, hbk_q] at hmem
    exact hfresh hmem

/-- Rejected CLI run (`RunRejectedKg ev`) extends `ExplainsKeygen` with unchanged `(g, ss, vis)`. -/
theorem explainsKeygen_snoc_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev) (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]) :=
  Symbolic.Proofs.Keygen.SlotEnv.explainsKeygen_snoc_rejected_run hexp hrej

private abbrev not_readCollisionKeygen_snoc_rejected :=
  @Symbolic.Proofs.Keygen.SlotEnv.not_readCollisionKeygen_snoc_rejected

/-! ## 4. Multi-Key Binary-to-Crypto Contract, `gamma` Agreement, and Representation Non-Emptiness -/

theorem toByteVec_toList_of_len {n : Nat} {b : HwBytes} (h : b.length = n) :
    (CryptoGames.MLKEM.toByteVec n b).toList = b := by
  apply List.ext_getElem
  · rw [List.Vector.toList_length, h]
  · intro i _ hi₂
    simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      Option.getD_some]

private theorem toByteVec_eq_bytesToVec_of_len {n : Nat} {b : HwBytes} (h : b.length = n) :
    CryptoGames.MLKEM.toByteVec n b = bytesToVec n b := by
  apply List.Vector.eq
  rw [toByteVec_toList_of_len h]
  unfold bytesToVec
  change b = (b ++ List.replicate n 0#8).take n
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

theorem kyber1024KeyPair_snd_len (seed : HwBytes) : (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]
  exact List.Vector.toList_length _

/-- Synthetic single-key `ProtocolSetup` carrying Bob's chosen `(kseed, opkSec?)` so existing
`RecvPrekeyNewContract` / `RecvPrekeyNewTie` byte-level KDF, SPQR-salt, and MAC bridges apply
verbatim to arbitrary `kpkId ∈ 1..=ks.nB+1` and `opkId ∈ none ∪ 1..=ks.nB`. -/
@[expose] noncomputable def syntheticSetupKg (ks : KeygenSetup) (kseed : HwBytes)
    (opkSec? : Option HwBytes) : DY.Libsignal.Composed.Refinement.ProtocolSetup where
  alice := ks.alice
  bob := ks.bob
  withOpk := opkSec?.isSome
  regIdA := DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsA
  regIdB := DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB
  spkId := 1#32
  kpkId := 1#32
  opkId := 1#32
  kyberSecB := kyberKey (kyber1024KeyPair kseed).2
  fresh := fun ts n =>
    if ts = 0 ∧ n = 32 then keygenIkSec ks.coinsA
    else if ts = 5 ∧ n = 32 then keygenIkSec ks.coinsB
    else if ts = 10 ∧ n = 32 then keygenSpkSec ks.coinsB
    else if ts = 16 ∧ n = 64 then kseed
    else if ts = 22 ∧ n = 32 then opkSec?.getD (List.replicate 32 0#8)
    else List.replicate n 0#8
  opaqueBytes := fun _ => []

theorem syntheticSetupKg_secretBytes (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kseed : HwBytes) (opkSec? : Option HwBytes) :
    let r := syntheticSetupKg ks kseed opkSec?
    secretBytes r 0 = keygenIkSec ks.coinsA ∧
    secretBytes r 1 = keygenIkSec ks.coinsB ∧
    secretBytes r 2 = keygenSpkSec ks.coinsB ∧
    (∀ sk, opkSec? = some sk → secretBytes r 6 = sk) := by
  have hs := Symbolic.Swarm.CREF.TR.secretBytes_eq (syntheticSetupKg ks kseed opkSec?) hwf.1
  refine ⟨?_, ?_, ?_, fun sk hsk => ?_⟩
  · rw [hs.1]; rfl
  · rw [hs.2.1]; rfl
  · rw [hs.2.2.1]; rfl
  · have hw : (syntheticSetupKg ks kseed opkSec?).withOpk = true := by simp [syntheticSetupKg, hsk]
    rw [hs.2.2.2.2 hw]; simp [syntheticSetupKg, hsk]

theorem syntheticSetupKg_kyberDecapsBytes (interp : ExternInterpretation)
    (ks : KeygenSetup) (kseed : HwBytes) (opkSec? : Option HwBytes) (ct : HwBytes) :
    kyberDecapsBytes interp (syntheticSetupKg ks kseed opkSec?) ct =
      interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct] := by
  rfl

private theorem realSpqrChainKeyKg_eq_spqrChainKeyOf {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    (realOpaqueSem interp).chainKey =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf (interpOfParams interp realPEParams) := by
  unfold Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf
  rw [sha256CompressFunction_interpOfParams]
  have hF : CryptoVerification.SignalSession.realCrypto.F = sha256CompressFunction interp := hmatch.1
  change Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB CryptoVerification.SignalSession.realCrypto.F =
    Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB (sha256CompressFunction interp)
  rw [hF]

private theorem rpkKg_acceptKeys_baseKey_ok {interp : ExternInterpretation} {X : UnreachedPqxdhPrimitives}
    (hAgree : ModelAgree interp realPEParams) (hExt : ExternContractsHoldCli interp)
    {ikBsk : HwBytes} (hikB_len : ikBsk.length = 32) {me : LocalIdentity} {k : ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {q : PreKeyFields} (hid : me.idPriv = bytesToVec 32 ikBsk)
    (hbk_take : q.baseKey.take 33 = djbKey m.baseKey) (hacc : acceptKeys (modelPrims X realPEParams)
      (acceptInput realPEParams me k m) = some dk) :
    ((q.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1) := by
  obtain ⟨hcanon, hdh2_ne⟩ := rpkNew_acceptKeys_some_guards hacc
  rw [hbk_take]
  dsimp only [djbKey, List.drop]
  obtain ⟨hlt, htf⟩ := isCanonical_modelPrims_inv hAgree X m.baseKey hcanon
  have hdh2_eq : ofU8 ((modelPrims X realPEParams).x25519
        (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      dhAgreeBytes interp ikBsk m.baseKey.toList := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C me.idPriv).privateKey.bytes)
      (vecU8 m.baseKey)) = _
    rw [hid]
    exact x25519_modelPrims_keyPairOf_bytesToVec hAgree X hikB_len m.baseKey
  have hclamp_len : (clamp ikBsk).length = 32 := by rw [clamp_length, hikB_len]
  have hlow : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat) = false := by
    cases hl : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat)
    · rfl
    · exfalso
      have hz := (hExt.1.x25519_agreement_zero_iff_low_order
        (clamp ikBsk) m.baseKey.toList hclamp_len m.baseKey.toList_length).mpr hl
      have hdh2_zero : ofU8 ((modelPrims X realPEParams).x25519
            (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
          List.replicate 32 0#8 := by
        rw [hdh2_eq]
        simpa [dhAgreeBytes] using hz
      have hdh2_u8 : (modelPrims X realPEParams).x25519
            (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk =
          List.replicate 32 0 := by
        have h := congrArg toU8 hdh2_zero
        rw [toU8_ofU8_id] at h
        simpa [toU8] using h
      exact hdh2_ne hdh2_u8
  exact ⟨m.baseKey.toList_length, hlt, hlow, htf⟩

private theorem rpkKg_kemDecaps_modelPrims {interp : ExternInterpretation} (hAgree : ModelAgree interp realPEParams)
    (X : UnreachedPqxdhPrimitives) (kseed : HwBytes) (ct : List.Vector (BitVec 8) 1568) :
    ((modelPrims X realPEParams).kemDecaps (vecU8 (CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2))
      (vecU8 ct)).map ofU8 =
    some ((interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct.toList]).getD []) := by
  let kpkSec := CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2
  have hctLen : ((vecU8 ct).length == SignalPqxdh.kyberCtLen) = true := by
    simp [vecU8, toU8, SignalPqxdh.kyberCtLen]
  change (if (vecU8 ct).length == SignalPqxdh.kyberCtLen then
    some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 (vecU8 kpkSec)) (u8Vec SignalPqxdh.kyberCtLen (vecU8 ct))))
    else none).map ofU8 = _
  simp only [hctLen, ↓reduceIte]
  change (some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 (vecU8 kpkSec)) (u8Vec 1568 (vecU8 ct))))).map ofU8 = _
  have hu : ∀ {n : Nat} (v : List.Vector (BitVec 8) n), u8Vec n (vecU8 v) = v := fun v =>
    u8Vec_toU8_of_length v.2
  rw [hu kpkSec, hu ct, Option.map_some]
  have hof : ofU8 (vecU8 (realPEParams.Q.decaps kpkSec ct)) =
      (realPEParams.Q.decaps kpkSec ct).toList := ofU8_toU8_id _
  rw [hof]
  have hsec : kpkSec.toList = (kyber1024KeyPair kseed).2 := toByteVec_toList_of_len (kyber1024KeyPair_snd_len kseed)
  have hk := hAgree.2.2.2.2.2.2 kpkSec ct
  rw [hsec] at hk
  rw [hk]; rfl

private theorem ourId_eq_of_idPriv_kg {interp : ExternInterpretation} (hAgree : ModelAgree interp realPEParams)
    {ikBsk : HwBytes} (hikB_len : ikBsk.length = 32) {me : LocalIdentity} (hid : me.idPriv = bytesToVec 32 ikBsk) :
    (⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ : CryptoGames.LibsignalSession.IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp ikBsk).getD i.val 0#8)⟩⟩ := by
  rw [hid]
  have hec := ecKey_pubBytes_eq_djbKey_keyPairOf hAgree hikB_len
  have htl : (keyPairOf realPEParams.C (bytesToVec 32 ikBsk)).publicKey.bytes.toList =
      pubBytes interp ikBsk := (List.cons.inj hec.symm).2
  exact congrArg CryptoGames.LibsignalSession.IdentityKey.mk
    (congrArg CryptoGames.LibsignalSession.PublicKey.mk (vector_eq_ofFn_getD_of_toList_eq _ _ htl))

private structure RecvAcceptContractKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (stB : PqParty) (b pt : HwBytes) (q : PreKeyFields)
    (kpkId : BitVec 32) (pqskTerm : DY.Bytes) (kseed ct_wire : HwBytes)
    (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes) : Prop where
  parse_eq : parsePreKeyWire b = some q
  ver_eq : q.version = 4
  spk_eq : q.signedPreKeyId = 1#32
  id_eq : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  kpk_q : q.kyberPreKeyId = some kpkId
  kpk_range : 1 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1
  pqsk_eq : bobPqskTerm? ks kpkId = some pqskTerm
  kseed_eq : keygenKyberSeed? ks.coinsB ks.nB kpkId = some kseed
  ct_q : q.kyberCiphertext = some (kyberKey ct_wire)
  ct_len : ct_wire.length = 1568
  opk_cases : (q.preKeyId = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
    (∃ oidx, oidx < ks.nB ∧ q.preKeyId = some (BitVec.ofNat 32 (oidx + 1)) ∧
      opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
      opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
      stB.oneTime[oidx]? =
        some (BitVec.ofNat 32 (oidx + 1), some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx))))
  tryFrom_ok : SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner
  inner_ver : q.inner.messageVersion = BitVec.ofNat 8 DY.Libsignal.TripleRatchet.messageVersion.toNat
  ctr_le : q.inner.counter.toNat ≤ maxForwardJumps
  pqRatchet_ne : q.inner.pqRatchet ≠ []
  baseKey_ec : q.baseKey.take 33 = ecKey ((q.baseKey.take 33).drop 1)
  baseKey_ok : ((q.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1)
  rk_not_low : DY.X25519.isLowOrderKey (q.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false
  mac_eq : bobExpectedMacBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire =
      q.message.drop (q.message.length - 8)
  dec_eq : interp aesCbcDecryptSymbol [q.inner.ciphertext,
       Symbolic.Swarm.CREF.TR.trCipherKeyBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2,
       (Symbolic.Swarm.CREF.TR.trIvBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2).take 16] =
      some pt

/-- Shared `syntheticSetupKg` → `AcceptSt0ModelInvs` + `tryDecryptWithStateW` derivation for
arbitrary `0 ≤ nB ≤ 100`, reused by both `rpkKg_accept_contract_core` and `SlotRecvNo`. -/
theorem rpkKg_acceptSt0_and_decrypt {interp : ExternInterpretation} (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {me : LocalIdentity} {pt : HwBytes} {q : PreKeyFields}
    {m : PreKeyMessageFields} {k : ResponderPreKeySecrets} {dk : SignalPqxdh.DRKey}
    {expected : Option HwBytes} {coins : BitVec 256} {st_dec : SessionState HwBytes}
    {X : UnreachedPqxdhPrimitives} {kseed : HwBytes} {opkSec? : Option HwBytes}
    (hq_msg : m.inner = q.message) (hq_opk : q.preKeyId = m.opkId)
    (hq_ct : q.kyberCiphertext = some (kyberKey m.kyberCt.toList)) (hq_bk : q.baseKey.take 33 = djbKey m.baseKey)
    (htry : SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hme_id : me.idPriv = CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsB))
    (hspk_priv : k.spkPriv = CryptoGames.MLKEM.toByteVec 32 (keygenSpkSec ks.coinsB))
    (hk_kpkSec : k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2) (hopk_cases :
      (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx)))
    (hacc : acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) = some dk)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
      q.inner .preKey coins
      (initializeRecipientSession (pqxdhSpqrSession realPEParams) ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩
        ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
        (bytesToKey32 (ofU8 dk.rootKey))
        (bytesToKey32 (ofU8 dk.chainKey))
        (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st_dec)) :
    let interp' := interpOfParams interp realPEParams
    let r := syntheticSetupKg ks kseed opkSec?
    let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
      ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩
      ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
      (bytesToKey32 (ofU8 dk.rootKey))
      (bytesToKey32 (ofU8 dk.chainKey))
      (bytesToKey32 (ofU8 dk.pqrKey))
    let pqrBytes := (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (sha256CompressFunction interp') (pqxdhIkmBytes
        (dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)))
        (dhAgreeBytes interp' (secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (dhAgreeBytes interp' (secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (q.preKeyId.map fun _ => dhAgreeBytes interp' (secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q))
        ((kyberDecapsBytes interp' r m.kyberCt.toList).getD []))).2.2
    (((q.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1)) ∧
    (q.inner.serialized = q.message ∧ q.message.length ≥ 8) ∧
    (secretBytes r 2).length = 32 ∧
    pqrBytes.length = 32 ∧
    (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp' pqrBytes [1#8] ∧
    Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r q st0 ∧
    (∀ sc, st0.senderChain = some sc → sc.ratchetKey.privateKey.bytes = List.Vector.ofFn (fun i =>
          (clamp (secretBytes r 2)).getD i.val 0#8)) ∧
    st0.version.toNat = q.inner.messageVersion.toNat ∧
    CryptoGames.LibsignalSession.Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.Cli.pureSpqrOf interp') expected q.inner .preKey coins) st0 = (.ok pt, st_dec) ∧
    CryptoGames.LibsignalSession.Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone (sha256CompressFunction interp')
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp')
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp')) expected q.inner .preKey coins) st0 = (.ok pt, st_dec) := by
  intro interp' r st0 pqrBytes
  have hAgree : ModelAgree interp realPEParams := hmatch
  have hAgree' : ModelAgree interp' realPEParams := (modelAgree_interpOfParams interp realPEParams).mpr hAgree
  have hExt' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hBridge' := rpkModelHookBridge_interpOfParams hAgree
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hikB_len : (keygenIkSec ks.coinsB).length = 32 := keygenIkSec_length hwf.2.2.2.2.2
  have hspk_len : (keygenSpkSec ks.coinsB).length = 32 := keygenSpkSec_length hwf.2.2.2.2.2
  have hme_btv : me.idPriv = bytesToVec 32 (keygenIkSec ks.coinsB) :=
    hme_id.trans (toByteVec_eq_bytesToVec_of_len hikB_len)
  have hspk_btv : k.spkPriv = bytesToVec 32 (keygenSpkSec ks.coinsB) :=
    hspk_priv.trans (toByteVec_eq_bytesToVec_of_len hspk_len)
  have hbase := rpkKg_acceptKeys_baseKey_ok hAgree' hExt' hikB_len hme_btv hq_bk hacc
  have hek_q : Symbolic.Swarm.CREF.TR.ekBytes q = m.baseKey.toList := by
    unfold Symbolic.Swarm.CREF.TR.ekBytes; change (q.baseKey.drop 1).take (33 - 1) = m.baseKey.toList
    rw [← List.drop_take, hq_bk]; rfl
  have hdh1 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).spkBSk (acceptInput realPEParams me k m).hdr.ikAPk) =
      dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (vecU8 m.idPub)) = _
    rw [hspk_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hspk_len m.idPub,
      hid_pub, hsec.2.2.1, hsec.1, pubBytes_interpOfParams]
  have hdh2 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      dhAgreeBytes interp' (secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C me.idPriv).privateKey.bytes)
      (vecU8 m.baseKey)) = _
    rw [hme_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hikB_len m.baseKey, hek_q, hsec.2.1]
  have hdh3 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).spkBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      dhAgreeBytes interp' (secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (vecU8 m.baseKey)) = _
    rw [hspk_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hspk_len m.baseKey, hek_q, hsec.2.2.1]
  have hopk_inp : (q.preKeyId = none ∧ (acceptInput realPEParams me k m).hdr.opkId? = none ∧
        (acceptInput realPEParams me k m).opkBSk? = none) ∨
      (∃ id1 id2 opkSk, q.preKeyId = some id1 ∧ (acceptInput realPEParams me k m).hdr.opkId? = some id2 ∧
        (acceptInput realPEParams me k m).opkBSk? = some opkSk ∧
        ofU8 ((modelPrims X realPEParams).x25519 opkSk (acceptInput realPEParams me k m).hdr.ekAPk) =
          dhAgreeBytes interp' (secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q)) := by
    rcases hopk_cases with ⟨hm0, hk0, _⟩ | ⟨oidx, hoidx, hm1, hk1, hsec1⟩
    · exact Or.inl ⟨hq_opk.trans hm0, by simp [acceptInput, hm0], by simp [acceptInput, hk0, hm0]⟩
    · have hopk_len := keygenOpkSec_length hwf.2.2.2.2.2 hoidx
      have hbtv := toByteVec_eq_bytesToVec_of_len hopk_len
      refine Or.inr ⟨BitVec.ofNat 32 (oidx + 1), CryptoVerification.E2E.u32 (BitVec.ofNat 32 (oidx + 1)),
        vecU8 (keyPairOf realPEParams.C (bytesToVec 32 (keygenOpkSec ks.coinsB oidx))).privateKey.bytes,
        hq_opk.trans hm1, by simp [acceptInput, hm1], by simp [acceptInput, hk1, hm1, hbtv], ?_⟩
      change ofU8 ((modelPrims X realPEParams).x25519 _ (vecU8 m.baseKey)) = _
      rw [x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hopk_len m.baseKey, hek_q, hsec.2.2.2 _ hsec1]
  have hkem : ((modelPrims X realPEParams).kemDecaps
      (acceptInput realPEParams me k m).pqspkBSk (acceptInput realPEParams me k m).hdr.kemCt).map ofU8 =
      some ((kyberDecapsBytes interp' r m.kyberCt.toList).getD []) := by
    change ((modelPrims X realPEParams).kemDecaps (vecU8 k.kpkSec) (vecU8 m.kyberCt)).map ofU8 = _
    rw [hk_kpkSec, rpkKg_kemDecaps_modelPrims hAgree' X kseed m.kyberCt, syntheticSetupKg_kyberDecapsBytes]
  obtain ⟨hrk_eq, hck_eq, hpqr_eq, _, _, hpqr_len⟩ :=
    rpkNew_acceptKeys_eq_pqxdhKdfBytes hAgree' hdh1 hdh2 hdh3 hopk_inp hkem hacc
  have hmsg_ser := signalMessage_tryFrom_ok_serialized_and_len (hq_msg ▸ htry)
  have htheir : (⟨⟨m.idPub⟩⟩ : CryptoGames.LibsignalSession.IdentityKey) = ⟨⟨List.Vector.ofFn (fun i =>
        (pubBytes interp' (secretBytes r 0)).getD i.val 0#8)⟩⟩ :=
    theirId_eq_of_idPub_toList (by rw [hsec.1, pubBytes_interpOfParams, hid_pub])
  have hour : (⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ : CryptoGames.LibsignalSession.IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i =>
        (pubBytes interp' (secretBytes r 1)).getD i.val 0#8)⟩⟩ := by
    rw [hsec.2.1]; exact ourId_eq_of_idPriv_kg hAgree' hikB_len hme_btv
  have hspk_p : (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes = List.Vector.ofFn (fun i =>
        (clamp (secretBytes r 2)).getD i.val 0#8) := by
    rw [hspk_btv, hsec.2.2.1]; exact keyPairOf_bytesToVec_privateKey_eq_ofFn realPEParams.C hspk_len
  have hspqr_init : (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp' pqrBytes [1#8] := by
    rw [hpqr_eq]
    exact spqrPq_init_b2a_eq_spqrInitOf hAgree'
      (mlkemOf_interpOfParams interp realPEParams) (hmacFnOf_interpOfParams interp realPEParams) hpqr_len
  obtain ⟨hst0_inv, hsc0⟩ := acceptSt0ModelInvs_of_initializeRecipientSession
    (pqxdhSpqrSession realPEParams) hq_ct m.kyberCt.2 hbase hmsg_ser htheir hour hspk_p
    ⟨hrk_eq, hck_eq, hspqr_init⟩
  obtain ⟨hver_st0, hdecW, hdec_empty⟩ := tryDecryptFromRecord_ok_to_emptyAsNone hExt' hBridge' hdec
  exact ⟨hbase, hmsg_ser, by rw [hsec.2.2.1]; exact hspk_len, hpqr_len, hspqr_init,
    hst0_inv, hsc0, hver_st0, hdecW, hdec_empty⟩

private theorem rpkKg_accept_contract_core {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields} {m : PreKeyMessageFields}
    {k : ResponderPreKeySecrets} {dk : SignalPqxdh.DRKey} {expected : Option HwBytes}
    {coins : BitVec 256} {st_dec : SessionState HwBytes} {X : UnreachedPqxdhPrimitives}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes} (hparse_w : parsePreKeyWire b = some q)
    (hq_ver : q.version = 4) (hq_msg : m.inner = q.message) (hq_opk : q.preKeyId = m.opkId)
    (hq_spk : q.signedPreKeyId = m.spkId) (hq_kpk : q.kyberPreKeyId = some m.kpkId)
    (hq_ct : q.kyberCiphertext = some (kyberKey m.kyberCt.toList))
    (hq_bk : q.baseKey.take 33 = djbKey m.baseKey) (hq_ik : q.identityKey.take 33 = djbKey m.idPub)
    (htry : SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hme_id : stB.me.idPriv = CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsB)) (hspk_id : m.spkId = 1#32)
    (hspk_priv : k.spkPriv = CryptoGames.MLKEM.toByteVec 32 (keygenSpkSec ks.coinsB))
    (hkpk_id : m.kpkId = kpkId) (hkpk_range : 1 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1)
    (hpqsk : bobPqskTerm? ks kpkId = some pqskTerm) (hkseed : keygenKyberSeed? ks.coinsB ks.nB kpkId = some kseed)
    (hk_kpkSec : k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2) (hopk_cases :
      (m.opkId = none ∧ k.opk = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
        stB.oneTime[oidx]? =
          some (BitVec.ofNat 32 (oidx + 1), some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)))))
    (hacc : acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams stB.me k m) = some dk)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
      q.inner .preKey coins
      (initializeRecipientSession (pqxdhSpqrSession realPEParams) ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
        ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
        (bytesToKey32 (ofU8 dk.rootKey))
        (bytesToKey32 (ofU8 dk.chainKey))
        (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st_dec)) :
    RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed m.kyberCt.toList opkTerm? opkSec? := by
  let interp' := interpOfParams interp realPEParams
  let r := syntheticSetupKg ks kseed opkSec?
  have hExt' := externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hopk_s : (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx)) := by
    rcases hopk_cases with ⟨h1, h2, _, h4⟩ | ⟨o, ho, h1, h2, _, h4, _⟩
    · exact Or.inl ⟨h1, h2, h4⟩
    · exact Or.inr ⟨o, ho, h1, h2, h4⟩
  obtain ⟨hbase, hmsg_ser, hspk_r_len, _, _, hst0_inv, _, hver_st0, hdecW, _⟩ :=
    rpkKg_acceptSt0_and_decrypt hcontracts hmatch hwf hq_msg hq_opk hq_ct hq_bk htry
      hid_pub hme_id hspk_priv hk_kpkSec hopk_s hacc hdec
  obtain ⟨_, _, hctr_le, hpq_ne, _, hrk_low, _, ct_w, hct_w, _, hmac_fn, hdec_fn⟩ :=
    bobSaltSeed_keys_of_st0Invs hExt' hspk_r_len hst0_inv hdecW
  have hct_eq : ct_w = m.kyberCt.toList := by
    rw [hq_ct] at hct_w; injection hct_w with h1; injection h1 with _ h2; exact h2.symm
  subst hct_eq
  have hS_ck := realSpqrChainKeyKg_eq_spqrChainKeyOf hmatch
  have hp0 : (pubBytes interp' (secretBytes r 0)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.1]; exact hcontracts.1.x25519_public_key_length _
  have hp1 : (pubBytes interp' (secretBytes r 1)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.2.1]; exact hcontracts.1.x25519_public_key_length _
  have hmac' := verifyMac_true_imp_bobExpectedMacBytes hp0 hp1 hmsg_ser.1 (hmac_fn (realOpaqueSem interp) hS_ck)
  have hdec' := hdec_fn (realOpaqueSem interp) hS_ck
  have hdhAgree_eq : ∀ sk pk, dhAgreeBytes (interpOfParams interp realPEParams) sk pk =
      dhAgreeBytes interp sk pk := fun sk pk => by
    unfold dhAgreeBytes
    rw [interpOfParams_other interp realPEParams DY.Libsignal.Refinement.x25519AgreementSymbol _ (by decide)]
  have hcc_eq : ∀ rk pk sk, createChainKeyBytes (interpOfParams interp realPEParams) rk pk sk =
      createChainKeyBytes interp rk pk sk := fun rk pk sk => by
    unfold createChainKeyBytes
    rw [sha256CompressFunction_interpOfParams, hdhAgree_eq]
  have hbss_eq : bobSaltSeedBytes (interpOfParams interp realPEParams) r (realOpaqueSem interp) q m.kyberCt.toList =
      bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList := by
    unfold bobSaltSeedBytes
    simp only [sha256CompressFunction_interpOfParams, pubBytes_interpOfParams,
      kyberDecapsBytes_interpOfParams, hdhAgree_eq, hcc_eq]
  have hmac_final : bobExpectedMacBytes interp r (realOpaqueSem interp) q m.kyberCt.toList =
      q.message.drop (q.message.length - 8) := by
    have hbm_eq : bobExpectedMacBytes (interpOfParams interp realPEParams) r (realOpaqueSem interp) q m.kyberCt.toList =
        bobExpectedMacBytes interp r (realOpaqueSem interp) q m.kyberCt.toList := by
      unfold bobExpectedMacBytes
      simp only [sha256CompressFunction_interpOfParams, pubBytes_interpOfParams,
        kyberDecapsBytes_interpOfParams, hdhAgree_eq, hcc_eq]
    dsimp only [interp'] at hmac'; rwa [hbm_eq] at hmac'
  have hdec_final : interp aesCbcDecryptSymbol [q.inner.ciphertext,
       Symbolic.Swarm.CREF.TR.trCipherKeyBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).1
         (bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).2,
       (Symbolic.Swarm.CREF.TR.trIvBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).1
         (bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).2).take 16] =
      some pt := by
    rw [sha256CompressFunction_interpOfParams, hbss_eq,
      interpOfParams_other interp realPEParams aesCbcDecryptSymbol _ (by decide)] at hdec'
    exact hdec'
  exact
    { parse_eq := hparse_w, ver_eq := hq_ver, spk_eq := hq_spk.trans hspk_id
      id_eq := by rw [hq_ik]; exact congrArg ecKey hid_pub
      kpk_q := hq_kpk.trans (congrArg some hkpk_id), kpk_range := hkpk_range
      pqsk_eq := hpqsk, kseed_eq := hkseed, ct_q := hq_ct, ct_len := m.kyberCt.2
      opk_cases := by
        rcases hopk_cases with ⟨hm0, _, ht0, hs0⟩ | ⟨oidx, hoidx, hm1, _, ht1, hs1, hget⟩
        · exact Or.inl ⟨hq_opk.trans hm0, ht0, hs0⟩
        · exact Or.inr ⟨oidx, hoidx, hq_opk.trans hm1, ht1, hs1, hget⟩
      tryFrom_ok := hq_msg ▸ htry, inner_ver := version_eq_four_of_st0_eq hver_st0
      ctr_le := hctr_le, pqRatchet_ne := hpq_ne, baseKey_ec := by rw [hq_bk]; rfl
      baseKey_ok := hbase, rk_not_low := hrk_low, mac_eq := hmac_final, dec_eq := hdec_final }

private theorem rpkKg_accept_contract {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg} {c : CliCallKg} {out : HwBytes} {stB : PqParty}
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hrecvContract : BobPrekeyRecvContract stB c 0 out) :
    ∃ (body : HwBytes) (q : PreKeyFields) (kpkId : BitVec 32) (pqskTerm : DY.Bytes)
      (kseed ct_wire : HwBytes) (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes),
      c.stdin = wirePrekey :: body ∧
      RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
        kpkId pqskTerm kseed ct_wire opkTerm? opkSec? ∧
      ∀ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ →
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ →
        FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q := by
  obtain ⟨body, q, m, k, dk, st1, expected, st_dec, X,
    hstdin, hparse, hq_ver, hq_msg, hq_opk, hq_spk, hq_kpk, hq_ct, hq_bk, hq_ik,
    htry, htrust, hpre, _, _, hacc, hdec, hmk⟩ := hrecvContract.exit_zero_model rfl
  have hparse_w : parsePreKeyWire c.stdin = some q := by
    rw [hstdin]
    exact hparse
  have hpeer := peerId_eq_of_trusts_bobKeyStore hB htrust
  rw [hB.peerId_eq] at hpeer
  have hid_vec : m.idPub = CryptoGames.MLKEM.toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA)) := by
    have h1 := Option.some.inj hpeer
    have h2 := congrArg CryptoGames.LibsignalSession.IdentityKey.publicKey h1
    exact congrArg CryptoGames.LibsignalSession.PublicKey.bytes h2
  have hpA_len : (pubBytes interp (keygenIkSec ks.coinsA)).length = 32 :=
    hcontracts.1.x25519_public_key_length (clamp (keygenIkSec ks.coinsA))
  have hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA) := by
    rw [hid_vec, toByteVec_toList_of_len hpA_len]
  have hme_id : stB.me.idPriv = CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsB) :=
    congrArg CryptoVerification.E2E.LocalIdentity.idPriv hB.me_eq
  obtain ⟨hspk_id, _, hspk_priv, hkpk_cases, hopk_inv⟩ := preKeysNamedBy_of_bobKeyStore hB hpre
  have hkpk_data : ∃ (pqskTerm : DY.Bytes) (kseed : HwBytes), 1 ≤ m.kpkId.toNat ∧ m.kpkId.toNat ≤ ks.nB + 1 ∧
        bobPqskTerm? ks m.kpkId = some pqskTerm ∧
        keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
        k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2 := by
    rcases hkpk_cases with ⟨hk1, _, _, hsec1⟩ | ⟨kidx, hkidx, hkid_eq, _, _, _, hsec2⟩
    · dsimp only [expectedKyberKey] at hsec1
      refine ⟨randTerm 16 64, keygenLrKyberSeed ks.coinsB, by rw [hk1]; decide, by rw [hk1]; simp,
        by rw [hk1]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩),
        by rw [hk1]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩), hsec1⟩
    · dsimp only [expectedKyberKey] at hsec2
      have hnat : m.kpkId.toNat = kidx + 2 := by
        rw [hkid_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      have hnat2 : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      refine ⟨randTerm (26 + 10 * kidx) 64, keygenOtKyberSeed ks.coinsB kidx, by omega, by omega,
        by rw [hkid_eq]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩),
        by rw [hkid_eq]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩), hsec2⟩
  obtain ⟨pqskTerm, kseed, hkpk_ge, hkpk_le, hpqsk, hkseed, hk_kpkSec⟩ := hkpk_data
  have hopk_data : ∃ (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes),
        (m.opkId = none ∧ k.opk = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
        (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
          k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
          opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
          opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
          stB.oneTime[oidx]? =
            some (BitVec.ofNat 32 (oidx + 1), some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)))) := by
    rcases hopk_inv with ⟨hm0, hk0⟩ | ⟨oidx, hoidx, hm1, hget, hk1⟩
    · exact ⟨none, none, Or.inl ⟨hm0, hk0, rfl, rfl⟩⟩
    · exact ⟨some (randTerm (22 + 10 * oidx) 32), some (keygenOpkSec ks.coinsB oidx),
        Or.inr ⟨oidx, hoidx, hm1, hk1, rfl, rfl, hget⟩⟩
  obtain ⟨opkTerm?, opkSec?, hopk_cases⟩ := hopk_data
  have hcontract := rpkKg_accept_contract_core hcontracts hmatch hwf hparse_w hq_ver hq_msg
    hq_opk hq_spk hq_kpk hq_ct hq_bk hq_ik htry hid_pub hme_id hspk_id hspk_priv rfl
    ⟨hkpk_ge, hkpk_le⟩ hpqsk hkseed hk_kpkSec hopk_cases hacc hdec
  refine ⟨body, q, m.kpkId, pqskTerm, kseed, m.kyberCt.toList, opkTerm?, opkSec?,
    hstdin, hcontract, fun g' ss' vis' hex' hnrc' => ?_⟩
  exact freshKyberPreKeyOnKg_of_bobKeyStore hwf hB hstepInv hspk_id hq_kpk hq_bk hmk hex' hnrc'

private theorem rpkKg_rep_ek_ct_gamma {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b : HwBytes}
    {q : PreKeyFields} {ct_wire : HwBytes} {x : PreKeyRepKg} (hp : parsePreKeyWire b = some q)
    (hct_q : q.kyberCiphertext = some (kyberKey ct_wire))
    (hx : x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b) :
    gamma interp S g x.ek = Symbolic.Swarm.CREF.TR.ekBytes q ∧
    gamma interp S g x.ct = ct_wire ∧
    DY.Libsignal.Composed.Refinement.Keygen.FaithfulInnerKg interp S g x.msg q := by
  rcases hx with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂, hp₂, hFaith⟩
  cases hp.symm.trans hp₁
  cases hp.symm.trans hp₂
  have hek : gamma interp S g x.ek = Symbolic.Swarm.CREF.TR.ekBytes q := by
    have hdrop := congrArg (List.drop 1) hbk₁
    rw [List.drop_take] at hdrop
    exact hdrop.symm
  have hct : gamma interp S g x.ct = ct_wire := by
    rw [hct_q] at hct₁
    unfold kyberKey at hct₁
    injection hct₁ with h1
    injection h1 with _ h2
    exact h2.symm
  exact ⟨hek, hct, hFaith⟩

private theorem rpkKg_bobSaltSeed_gamma {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x : PreKeyRepKg} {msg : TRSignalMsg} (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x)
    (hx : x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b) (hparse0 : parseTrSignalMsg x.msg = some msg) :
    let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
    let r := syntheticSetupKg ks kseed opkSec?
    ∃ (c' : RecvChain) (stSpqr salt seed : DY.Bytes),
      consumeMessageKey (bobInitChainKg keys msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A) msg.pqRatchet (preKeySpqrIndex q) = some (stSpqr, salt) ∧
      gamma interp S g salt = (bobSaltSeedBytes interp r S q ct_wire).1 ∧
      gamma interp S g seed = (bobSaltSeedBytes interp r S q ct_wire).2 ∧
      gamma interp S g msg.ciphertext = q.inner.ciphertext ∧
      gamma interp S g (computeMac (trMsgKeys salt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire) =
        gamma interp S g msg.mac ∧
      interp aesCbcDecryptSymbol [gamma interp S g msg.ciphertext, gamma interp S g (trMsgKeys salt seed).cipherKey,
         (gamma interp S g (trMsgKeys salt seed).iv).take 16] = some pt := by
  intro keys r
  obtain ⟨hek_gamma, hct_gamma, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx
  rcases hFaith with ⟨msg₁, hparse₁, hwire_g, hmac_g, _, hcipher_g, hrk_g, hpq_g, hctr_eq, _⟩
  rw [hparse0] at hparse₁
  cases Option.some.inj hparse₁
  have hctr_le : msg.counter.toNat ≤ maxForwardJumps := by
    rw [hctr_eq]; exact hc.ctr_le
  obtain ⟨c', hcmk⟩ := Symbolic.Swarm.CREF.TR.consumeMessageKey_index_zero
    msg.ratchetKey (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter hctr_le 2
  have hpq_ne : gamma interp S g msg.pqRatchet ≠ [] := by
    rw [hpq_g]; exact hc.pqRatchet_ne
  obtain ⟨stSpqr, salt, hspqr, hsalt_gamma⟩ :=
    Symbolic.Swarm.CREF.TR.spqrRecv_init_b2a_of_gamma_ne_nil interp S g keys.pqr
      msg.pqRatchet (preKeySpqrIndex q) hpq_ne
  set seed := (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
      (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter.toNat)).2
  have hmems := setupRandomsAtN_bob_mem ks hwf
  have hg0 : gamma interp S g (randTerm 0 32) = keygenIkSec ks.coinsA := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.1, ks_fresh_ikA]
  have hg5 : gamma interp S g (randTerm 5 32) = keygenIkSec ks.coinsB := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.2.1, ks_fresh_ikB]
  have hg10 : gamma interp S g (randTerm 10 32) = keygenSpkSec ks.coinsB := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.2.2.1, ks_fresh_spkB]
  have hpk0 : gamma interp S g (DY.DiffieHellman.dhPk (randTerm 0 32)) = pubBytes interp (keygenIkSec ks.coinsA) := by
    rw [gamma_dhPk, hg0]; rfl
  have hpk5 : gamma interp S g (DY.DiffieHellman.dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB) := by
    rw [gamma_dhPk, hg5]; rfl
  have hss_gamma : gamma interp S g ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD
          (DY.PQKem.kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct_wire]).getD [] := by
    rw [← hct_gamma]
    exact gamma_bobKemShareN hwf hsetup hnk hc.kpk_q hc.pqsk_eq hc.kseed_eq
      (hct_gamma.symm ▸ hc.ct_q) (hct_gamma.symm ▸ hc.ct_len)
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hopk_gamma : Option.map (gamma interp S g) (opkTerm?.map (agree x.ek ·)) = q.preKeyId.map fun _ =>
        dhAgreeBytes interp (secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    rcases hc.opk_cases with ⟨hp0, ht0, _⟩ | ⟨oidx, hoidx, hp1, ht1, hs1, _⟩
    · simp [hp0, ht0]
    · have hgo : gamma interp S g (randTerm (22 + 10 * oidx) 32) = keygenOpkSec ks.coinsB oidx := by
        rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 oidx hoidx).1, ks_fresh_opkB ks hoidx]
      simp only [hp1, ht1, Option.map_some, gamma_agree interp hcontracts.1, hgo, hek_gamma]
      dsimp only [r]
      rw [hsec.2.2.2 _ hs1]
      rfl
  have hikm_gamma : gamma interp S g (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
          (opkTerm?.map (agree x.ek ·))
          ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD (DY.PQKem.kemRejKey pqskTerm x.ct))) =
      pqxdhIkmBytes (dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0))) (dhAgreeBytes interp
          (secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (dhAgreeBytes interp (secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (q.preKeyId.map fun _ => dhAgreeBytes interp (secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q))
        ((kyberDecapsBytes interp r ct_wire).getD []) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_pqxdhIkm, hopk_gamma, gamma_agree interp hcontracts.1,
      gamma_agree interp hcontracts.1,
      gamma_agree interp hcontracts.1,
      hpk0, hg5, hg10, hek_gamma, hss_gamma, hsec.1, hsec.2.1, hsec.2.2.1,
      syntheticSetupKg_kyberDecapsBytes]
    rfl
  have hkdf := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp S g
    (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
      (opkTerm?.map (agree x.ek ·))
      ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD (DY.PQKem.kemRejKey pqskTerm x.ct)))
  dsimp only at hkdf
  rw [hikm_gamma] at hkdf
  obtain ⟨hrk_kdf, _, hpqr_kdf⟩ := hkdf
  have hck0_gamma : gamma interp S g (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 =
      createChainKeyBytes interp (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (sha256CompressFunction interp) (pqxdhIkmBytes
            (dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0)))
            (dhAgreeBytes interp (secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q))
            (dhAgreeBytes interp (secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q))
            (q.preKeyId.map fun _ => dhAgreeBytes interp (secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q))
            ((kyberDecapsBytes interp r ct_wire).getD []))).1
        q.inner.senderRatchetKey.bytes.toList
        (secretBytes r 2) := by
    dsimp only [keys, bobHandshakeKeysKg]
    rw [Symbolic.Swarm.CREF.TR.gamma_createChain_snd interp hcontracts.1, hrk_kdf, hrk_g, hg10, hsec.2.2.1]
  have hsalt_eq : gamma interp S g salt = (bobSaltSeedBytes interp r S q ct_wire).1 := by
    rw [hsalt_gamma]
    dsimp only [keys, bobHandshakeKeysKg]
    rw [hpqr_kdf]; rfl
  have hseed_eq : gamma interp S g seed = (bobSaltSeedBytes interp r S q ct_wire).2 := by
    dsimp only [seed]
    rw [Symbolic.Swarm.CREF.TR.gamma_kdfCk_snd, Symbolic.Swarm.CREF.TR.gamma_chainKeyAt, hctr_eq, hck0_gamma]
    rfl
  have hck_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_cipherKey interp S g salt seed
  have hmk_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_macKey interp S g salt seed
  have hiv_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_iv interp S g salt seed
  have hmac_eq : gamma interp S g (computeMac (trMsgKeys salt seed).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire) =
      gamma interp S g msg.mac := by
    rw [Symbolic.Swarm.CREF.TR.gamma_computeMac, hmk_tmk, hsalt_eq, hseed_eq,
      Symbolic.Swarm.CREF.TR.gamma_serializedIk, Symbolic.Swarm.CREF.TR.gamma_serializedIk,
      hpk0, hpk5, hwire_g, hmac_g, ← hsec.1, ← hsec.2.1]
    exact hc.mac_eq
  have hdec_eq : interp aesCbcDecryptSymbol [gamma interp S g msg.ciphertext,
         gamma interp S g (trMsgKeys salt seed).cipherKey,
         (gamma interp S g (trMsgKeys salt seed).iv).take 16] = some pt := by
    rw [hcipher_g, hck_tmk, hiv_tmk, hsalt_eq, hseed_eq]
    exact hc.dec_eq
  exact ⟨c', stSpqr, salt, seed, hcmk, hspqr, hsalt_eq, hseed_eq, hcipher_g, hmac_eq, hdec_eq⟩

private theorem rpkKg_reps_nonempty {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?) :
    ∃ x, x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b := by
  obtain ⟨v, f, mac, _hv, hb, hmac_len, hv3, hv4, hrk_len, hc_lt, hpc_lt, hver_m, hrk_m, hctr_m, _hpc_m, hct_m⟩ :=
    DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform q.message q.inner hc.tryFrom_ok
  let rk_term := Symbolic.Swarm.CREF.TR.RecvRep.x25519KeyTerm f.ratchetKey
  let ct_term := litOf f.ciphertext
  let pq_term := litOf q.inner.pqRatchet
  let mac_term := litOf mac
  let wire := DY.TrWire.trWireMsg (UInt8.ofNat f.version) rk_term
    (UInt32.ofNat f.counter) (UInt32.ofNat f.previousCounter) ct_term pq_term v
  let msgTerm := DY.Concat.concat wire mac_term
  let msg : TRSignalMsg :=
    { wire := wire, mac := mac_term, version := UInt8.ofNat f.version % 16,
      ratchetKey := rk_term, counter := UInt32.ofNat f.counter,
      ciphertext := ct_term, pqRatchet := pq_term }
  have hrk_gamma : gamma interp S g rk_term = f.ratchetKey :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_x25519KeyTerm interp S g f.ratchetKey hrk_len
  have hct_gamma : gamma interp S g ct_term = f.ciphertext := gamma_litOf interp S g f.ciphertext
  have hpq_gamma : gamma interp S g pq_term = q.inner.pqRatchet := gamma_litOf interp S g q.inner.pqRatchet
  have hmac_gamma : gamma interp S g mac_term = mac := gamma_litOf interp S g mac
  have hmac_sym_len : mac_term.length = DY.Trunc.trunc8Length := by
    dsimp only [mac_term]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.length_litOf, hmac_len]; rfl
  have hparse : parseTrSignalMsg msgTerm = some msg :=
    Symbolic.Swarm.CREF.TR.RecvRep.parseTrSignalMsg_concat_trWireMsg f.version rk_term f.counter
      f.previousCounter ct_term pq_term v mac_term hmac_sym_len
  have hv_toNat : (UInt8.ofNat f.version).toNat = f.version := Nat.mod_eq_of_lt (by omega)
  have hc_toNat : (UInt32.ofNat f.counter).toNat = f.counter := Nat.mod_eq_of_lt hc_lt
  have hpc_toNat : (UInt32.ofNat f.previousCounter).toNat = f.previousCounter := Nat.mod_eq_of_lt hpc_lt
  have hwire_gamma : gamma interp S g wire = trWireBytes (g.addr wire) v f q.inner.pqRatchet := by
    dsimp only [wire]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_trWireMsg, hrk_gamma, hct_gamma, hpq_gamma,
      hv_toNat, hc_toNat, hpc_toNat]
    cases f; rfl
  have hb_inst : q.message = trWireBytes (g.addr wire) v f q.inner.pqRatchet ++ mac :=
    hb (g.addr wire) q.inner.pqRatchet
  have hmsg_gamma : gamma interp S g msgTerm = q.message := by
    dsimp only [msgTerm]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_concat, hwire_gamma, hmac_gamma, ← hb_inst]
  have hmac8 : mac.length = 8 := hmac_len
  have htake : q.message.take (q.message.length - 8) = trWireBytes (g.addr wire) v f q.inner.pqRatchet := by
    rw [hb_inst, List.length_append, hmac8, Nat.add_sub_cancel]
    exact List.take_left' rfl
  have hdrop : q.message.drop (q.message.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac8, Nat.add_sub_cancel]
    exact List.drop_left' rfl
  have hmsg_ak : msgTerm.AttackerKnows tr := by
    apply DY.Concat.attacker_knows_concat
    · exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _
        (Symbolic.Swarm.CREF.TR.RecvRep.knows_x25519KeyTerm _ _)
        (knows_litOf _ _)
        (knows_litOf _ _)
    · exact knows_litOf _ _
  let ekBytes := (q.baseKey.take 33).drop 1
  let ekTerm := litOf ekBytes
  let ctTerm := litOf ct_wire
  have hbk_eq : q.baseKey.take 33 = ecKey (gamma interp S g ekTerm) := by
    rw [gamma_litOf]
    exact hc.baseKey_ec
  have hopk_named : ∃ used, DY.Libsignal.Composed.Refinement.Keygen.OpkNamedKeygen ks b used := by
    rcases hc.opk_cases with ⟨hp0, _, _⟩ | ⟨oidx, hoidx, hp1, _, _, _⟩
    · exact ⟨false, q, hc.parse_eq, hp0⟩
    · refine ⟨true, q, hc.parse_eq, BitVec.ofNat 32 (oidx + 1), hp1, ?_, ?_⟩ <;>
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
        omega
  refine ⟨⟨ekTerm, ctTerm, msgTerm⟩, knows_litOf ekBytes tr, knows_litOf ct_wire tr, hmsg_ak, ⟨q, hc.parse_eq, hbk_eq,
      by rw [gamma_litOf]; exact hc.ct_q,
      hmsg_gamma.symm, hc.ver_eq, hc.spk_eq,
      ⟨kpkId, hc.kpk_q, hc.kpk_range.1, hc.kpk_range.2⟩,
      hc.id_eq, hopk_named⟩,
    ⟨q, hc.parse_eq, msg, hparse, by dsimp only [msg]; rw [hwire_gamma, htake],
      by dsimp only [msg]; rw [hmac_gamma, hdrop],
      by
        dsimp only [msg, mac_term]
        unfold spqrHeadedKg litOf
        rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF,
            DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]
        rfl,
      by dsimp only [msg]; rw [hct_gamma, hct_m],
      by dsimp only [msg]; rw [hrk_gamma, hrk_m],
      by dsimp only [msg]; rw [hpq_gamma],
      by dsimp only [msg]; rw [hc_toNat, hctr_m],
      by dsimp only [msg]; rw [Symbolic.Swarm.CREF.TR.RecvRep.u8OfNat_mod16_toNat f.version (by omega), hver_m]⟩⟩

/-! ## 5A. Shared `DyWP` Trace Invariants on `runTraceN ks ss'` -/

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr =>
    DY.Trace.le_trans _ _ _ ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property
      (runSteps_le ss (s.next tr))
private abbrev runSteps_le_kg := @runSteps_le
private abbrev runSteps_append := @Symbolic.Proofs.Keygen.SlotEnv.runSteps_append
private theorem runSteps_reachable (ss : List Step) (tr : ExecTrace)
    (h : tr.Reachable DY.Libsignal.Composed.reachability) (hwf : StepsWF ss tr) :
    (runSteps ss tr).Reachable DY.Libsignal.Composed.reachability :=
  Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable ss h hwf
private abbrev no_registerCorrupt_of_matchesEventsAtKeygen := @Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen
private theorem traceOkR_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR (runTraceN ks ss) (runTraceN ks ss) :=
  Symbolic.Proofs.DyWP.TraceWP.traceOkR_runTraceN ks ss hnc
private abbrev macKdfSafe_kg_trunc8_inv_strong := @Symbolic.Proofs.DyWP.TraceWP.macKdfSafe_kg_trunc8_inv_strong

private theorem runTraceN_reachable_of_explains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability :=
  runSteps_reachable ss (setupTraceN ks) hexp.2.2.2.1.2.1 hexp.2.2.2.1.2.2.1

private theorem availableIkShapeId_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) {st : TRState}
    (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk := by
  obtain ⟨_, _, hat⟩ := Symbolic.Proofs.DyWP.TraceWP.trStateStoredAt_of_mem_availableStatesKeygen hst
  exact Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_of_traceIkOk_stored
    (Symbolic.Proofs.DyWP.TraceWP.traceIkOk_runTraceN ks ss hnc) hat

private theorem spStateRk_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) {st : TRState}
    (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpStateRk (LoggedIkmRk (runTraceN ks ss)) (runTraceN ks ss).length st := by
  have htr := traceOkR_runTraceN (ks := ks) hnc
  obtain ⟨p, j, hat⟩ := Symbolic.Proofs.DyWP.TraceWP.trStateStoredAt_of_mem_availableStatesKeygen hst
  change ((runTraceN ks ss).at? j : Option Symbolic.Swarm.CREF.TR.G1.Ik.IkStEntry) = some ⟨⟨p, st⟩⟩ at hat
  unfold DY.Trace.at? at hat
  split at hat
  · next hj => exact ((htr j hj).1 ⟨⟨p, st⟩⟩ hat).mono_idx (Nat.le_of_lt hj)
  · cases hat

private theorem pqSkAt_of_runTraceN_at? {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) {j : Nat} {me : Participant} {st : PQXDHState}
    (h : (runTraceN ks ss).at? j = some (StE me st)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.PQSkAt (runTraceN ks ss) j st := by
  have htr := traceOkR_runTraceN (ks := ks) hnc
  change ((runTraceN ks ss).at? j : Option Symbolic.Swarm.CREF.TR.G1.Ik.IkPQStEntry) = some ⟨⟨me, st⟩⟩ at h
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr j hj).2 ⟨⟨me, st⟩⟩ h
  · cases h

private theorem aliceKemLen32_of_explainsKeygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    AliceKemLen32 interp S g (runTraceN ks ss) :=
  Symbolic.Proofs.DyWP.TraceWP.aliceKemLen32_of_matchesEventsKeygen hexp.2.2.1 hexp.2.2.2.2

private theorem ptEntry_mem_vis_is_randTerm32
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds bobBk tr ss evs vis}
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (v : VisEntry) (hv : v ∈ vis) (hk : v.kind = .pt) :
    ∃ ts, v.terms = [randTerm ts 32] :=
  Symbolic.Proofs.DyWP.TraceWP.ptEntry_mem_vis_is_randTerm32 hM v hv hk

private theorem trunc8_not_mem_plaintextTermsKg (vis : List VisEntry)
    (hpt : ∀ v ∈ vis, v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32]) (inp : DY.Bytes) :
    DY.Trunc.trunc8 inp ∉ plaintextTermsKg vis := by
  intro hmem
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hv_mem, hv_pt⟩ := List.mem_filter.mp hv
  obtain ⟨ts, hts⟩ := hpt v hv_mem (beq_iff_eq.mp hv_pt)
  rw [hts, List.mem_singleton] at hu
  have hvw := congrArg (fun b => b.view? DY.Trunc.Trunc8.SubF) hu
  change (({ input := inp } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF =
    (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF at hvw
  rw [DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF),
    DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF _] at hvw
  cases hvw

private theorem hmac_wire_attackerKnows_inv_memo_of_kdf_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (ck₁ salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes)
    (hseed₁ : seed₁ = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01)) (hinp_ak : inp₀.AttackerKnows T)
    (hsh : (gamma' interp S g inp₀).shape =
      (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed₁).macKey
        (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes, salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T ∧
      (gamma' interp S g salt₀).shape = (gamma' interp S g salt₁).shape ∧
      (gamma' interp S g seed₀).shape = (gamma' interp S g seed₁).shape := by
  obtain ⟨salt₀, seed₀, h1, h2, h3, h4, _⟩ :=
    Symbolic.Proofs.DyWP.TraceWP.hmac_wire_attackerKnows_inv_memo_of_kdf hreach hparse₀ ⟨ck₁, hseed₁⟩ hinp_ak hsh
  exact ⟨salt₀, seed₀, h1, h2, h3, h4⟩

private theorem bobTrialGuardKg_of_contract {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    {x : PreKeyRepKg} {msg : TRSignalMsg} (hx : x ∈ preKeyRepresentationsOnKeygen
      interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b)
    (hparse : parseTrSignalMsg x.msg = some msg) :
    bobOpkKg? ks q = some opkTerm? ∧
    bobPqskKg? ks q = some pqskTerm ∧
    bobTrialGuardKg ks (runTraceN ks ss') q x msg opkTerm? = true := by
  have hopk_q : bobOpkKg? ks q = some opkTerm? := by
    unfold bobOpkKg?
    rcases hc.opk_cases with ⟨hp0, ht0, _⟩ | ⟨oidx, hoidx, hp1, ht1, _, _⟩
    · rw [hp0, ht0]
    · rw [hp1, ht1]; dsimp only
      rw [bobOpkTerm?_eq_some_iff.mpr
        ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]; omega,
         by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]; omega,
         by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]⟩]
      rfl
  have hpq_q : bobPqskKg? ks q = some pqskTerm := by
    unfold bobPqskKg?; rw [hc.kpk_q]; exact hc.pqsk_eq
  obtain ⟨hek_g, _, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx
  rcases hFaith with ⟨msg₁, hparse₁, _, _, _, _, hrk_g, _, _, hver_eq⟩
  rw [hparse] at hparse₁; cases Option.some.inj hparse₁
  have hek_eq_drop : Symbolic.Swarm.CREF.TR.ekBytes q = (q.baseKey.take 33).drop 1 := by
    unfold Symbolic.Swarm.CREF.TR.ekBytes
    change (q.baseKey.drop 1).take (33 - 1) = (q.baseKey.take 33).drop 1
    exact (List.drop_take).symm
  have hek_low : DY.Libsignal.PQXDH.x25519LowOrder x.ek = false :=
    x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
      (realOpaqueSem interp) g' (by rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.2.1)
  have hrk_low : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false :=
    x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
      (realOpaqueSem interp) g' (by rw [hrk_g]; exact hc.rk_not_low)
  have hmsg_ver : msg.version = messageVersion := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change msg.version.toNat = messageVersion.toNat
    rw [hver_eq, hc.inner_ver]; decide
  have hopk_unused : opkTerm?.all (fun s => !opkUsedB (runTraceN ks ss') ks.bob (DY.DiffieHellman.dhPk s)) = true := by
    rcases hc.opk_cases with ⟨_, ht0, _⟩ | ⟨oidx, hoidx, _, ht1, _, hget⟩
    · rw [ht0]; rfl
    · rw [ht1]
      simp only [Option.all, Bool.not_eq_true']
      exact hstepInv.opk_unused_of_present g' ss' vis' hex' hnrc' oidx hoidx ⟨_, hget⟩
  refine ⟨hopk_q, hpq_q, ?_⟩
  unfold bobTrialGuardKg
  simp only [hc.baseKey_ok.2.1, decide_true, hc.baseKey_ok.2.2.1, hek_low, hmsg_ver,
    hc.rk_not_low, hrk_low, hopk_unused, Bool.not_false, Bool.and_self]

/-! ## 5B. Multi-Key Canonical Exact Representation (`rpkKg_exactRep_of_not_bobStartCollision`) -/

private def bobKemShareKg (pqskTerm ct : DY.Bytes) : DY.Bytes :=
  (errToOption (DY.PQKem.kemDecap pqskTerm ct)).getD (DY.PQKem.kemRejKey pqskTerm ct)

private theorem kemLeaf_bobKemShareKg (pqskTerm ct : DY.Bytes) : KemLeaf (bobKemShareKg pqskTerm ct) := by
  unfold bobKemShareKg
  cases hd : errToOption (DY.PQKem.kemDecap pqskTerm ct) with
  | none => exact .inr ⟨pqskTerm, ct, rfl⟩
  | some ss =>
    obtain ⟨e, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd
    exact .inl ⟨DY.PQKem.kemPk pqskTerm, e, rfl⟩

private def BobPreKeyIkmKg (pqskTerm : DY.Bytes) (opkTerm? : Option DY.Bytes)
    (x : PreKeyRepKg) (ikm : DY.Bytes) : Prop :=
  ikm = pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32)) (agree x.ek (randTerm 5 32))
    (agree x.ek (randTerm 10 32)) (opkTerm?.map (agree x.ek ·)) (bobKemShareKg pqskTerm x.ct)

private def LoggedOrBobIkmRkKg (T : ExecTrace) (pqskTerm : DY.Bytes)
    (opkTerm? : Option DY.Bytes) (x : PreKeyRepKg) (c : Bool) (ikm : DY.Bytes) : Prop :=
  LoggedIkmRk T c ikm ∨ (c = true ∧ BobPreKeyIkmKg pqskTerm opkTerm? x ikm)

private theorem runTraceN_at?_2 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks)) (setupTraceN_bob_layout ks hwf).2.2.1

private theorem runTraceN_at?_7 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks)) (setupTraceN_bob_layout ks hwf).2.2.2.2.2.1

private theorem runTraceN_at?_9 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 9 = some (StE ks.bob { kind := .identity, sk := randTerm 5 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks)) (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.1

private theorem runTraceN_at?_13 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 13 = some (StE ks.bob { kind := .signedPrekey, sk := randTerm 10 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks)) (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.1

private theorem runTraceN_at?_opk {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step)
    {oidx : Nat} (hoidx : oidx < ks.nB) :
    (runTraceN ks ss).at? (24 + 10 * oidx) =
      some (StE ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * oidx) 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    ((setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.2 oidx hoidx).2.1

private theorem ikAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    IkAt (runTraceN ks ss) 5 := by
  obtain ⟨t, _, hsk, hik⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_9 hwf ss)
  have ht : 5 = t := randTerm32_injective hsk
  exact ht ▸ hik

private theorem spkAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    SpkAt (runTraceN ks ss) 10 := by
  obtain ⟨t, _, hsk, hspk⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_13 hwf ss)
  have ht : 10 = t := randTerm32_injective hsk
  exact ht ▸ hspk

private theorem opkAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) {oidx : Nat} (hoidx : oidx < ks.nB) :
    OpkAt (runTraceN ks ss) (22 + 10 * oidx) := by
  obtain ⟨t, _, hsk, hopk⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_opk hwf ss hoidx)
  have ht : 22 + 10 * oidx = t := randTerm32_injective hsk
  exact ht ▸ hopk

private theorem pqpk_attackerKnows_of_bobPqskTerm? {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (ss : List Step) {kid : BitVec 32} {pqskTerm : DY.Bytes} (hpq : bobPqskTerm? ks kid = some pqskTerm) :
    (∃ t, pqskTerm = randTerm t 64) ∧
    (DY.PQKem.kemPk pqskTerm).AttackerKnows (runTraceN ks ss) := by
  rcases bobPqskTerm?_eq_some_iff.mp hpq with ⟨_, rfl⟩ | ⟨hge, hle, rfl⟩
  · have hnet := trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
      (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨⟨16, rfl⟩, attackerKnows_of_at?_network hnet⟩
  · have hidx : kid.toNat - 2 < ks.nB := by omega
    have hnet := trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
      ((setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.2 (kid.toNat - 2) hidx).2.2.2.2
    exact ⟨⟨26 + 10 * (kid.toNat - 2), rfl⟩, attackerKnows_of_at?_network hnet⟩

private theorem bobPreKeyIkmKg_roleHoles {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ss : List Step} (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} {m : DY.Bytes} (hm : BobPreKeyIkmKg pqskTerm opkTerm? x m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss_k : DY.Bytes), m = pqxdhIkm a b e d ss_k ∧ IkmRoleHoles
        (IkAt (runTraceN ks ss))
        (SpkAt (runTraceN ks ss))
        (OpkAt (runTraceN ks ss))
        (EkAt (runTraceN ks ss)) true a b e d ∧
      KemLeaf ss_k := by
  subst hm
  refine ⟨_, _, _, opkTerm?.map (agree x.ek ·), bobKemShareKg pqskTerm x.ct, rfl, ?_,
    kemLeaf_bobKemShareKg pqskTerm x.ct⟩
  refine ⟨⟨DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32)), 10, rfl,
      spkAt_bob_runTraceN hwf hnc⟩,
    ⟨DY.X25519.normalizeX25519Key x.ek, 5, rfl, ikAt_bob_runTraceN hwf hnc⟩,
    ⟨DY.X25519.normalizeX25519Key x.ek, 10, rfl, spkAt_bob_runTraceN hwf hnc⟩, fun v hv => ?_⟩
  rcases hopk_valid with rfl | ⟨oidx, hoidx, rfl⟩
  · cases hv
  · injection hv with hv; subst hv
    exact ⟨DY.X25519.normalizeX25519Key x.ek, 22 + 10 * oidx, rfl, opkAt_bob_runTraceN hwf hnc hoidx⟩

private theorem loggedOrBobIkmRkKg_roleHoles {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ss : List Step} (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} {c : Bool} {m : DY.Bytes} (h : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x c m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss_k : DY.Bytes), m = pqxdhIkm a b e d ss_k ∧ IkmRoleHoles
        (IkAt (runTraceN ks ss))
        (SpkAt (runTraceN ks ss))
        (OpkAt (runTraceN ks ss))
        (EkAt (runTraceN ks ss)) c a b e d ∧
      KemLeaf ss_k := by
  rcases h with hlog | ⟨rfl, hbob⟩
  · exact loggedIkmRk_roleHoles hlog
  · exact bobPreKeyIkmKg_roleHoles hwf hnc hopk_valid hbob

private theorem spineRk_bobChainKg_ckOut {T : ExecTrace} {pqskTerm : DY.Bytes}
    {opkTerm? : Option DY.Bytes} {x : PreKeyRepKg} {msg₀ : TRSignalMsg} (j : Nat) (b : Bool) :
    SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) false (ckOut b (chainKeyAt
          (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x).rk msg₀.ratchetKey (randTerm 10 32)).2 j)) := by
  let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
  have hB : LoggedOrBobIkmRkKg T pqskTerm opkTerm? x true
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
        (opkTerm?.map (agree x.ek ·)) (bobKemShareKg pqskTerm x.ct)) :=
    Or.inr ⟨rfl, rfl⟩
  have hrk0 : SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) true keys.rk := .hsRk hB
  have htop0 : Symbolic.Swarm.CREF.TR.G1.Spine.TopDhSecret keys.rk
      (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32))) 10 :=
    Symbolic.Swarm.CREF.TR.G1.Spine.topDhSecret_pqxdh
      (pk' := DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32))) (t := 10)
  have hh : Symbolic.Swarm.CREF.TR.G1.Spine.RkHole true keys.rk
      (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg₀.ratchetKey) (randTerm 10 32)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rkHole_true_intro htop0
  have hck : SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x)
      false (createChain keys.rk msg₀.ratchetKey (randTerm 10 32)).2 :=
    .rkStep2 hrk0 hh
  exact spineRk_ckOut b (spineRk_chainKeyAt hck j)

private theorem spineRk_bobSeedKg {T : ExecTrace} {pqskTerm : DY.Bytes}
    {opkTerm? : Option DY.Bytes} {x : PreKeyRepKg} {msg₀ : TRSignalMsg} {seed' : DY.Bytes} {c' : RecvChain}
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed', c')) :
    SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) false
      seed' := by
  have hck := spineRk_bobChainKg_ckOut (T := T) (pqskTerm := pqskTerm) (opkTerm? := opkTerm?)
    (x := x) (msg₀ := msg₀) 0 false
  exact (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_consumeMessageKey hck hcmk).1

unseal DY.Bytes in
private theorem kemLeaf_ne_concat_kg {ss l r : DY.Bytes} (hss : KemLeaf ss) : ss ≠ DY.Concat.concat l r := by
  intro h
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.Concat.Concat.SubF) h
  have hsome : DY.Bytes.view? (DY.Concat.concat l r) DY.Concat.Concat.SubF = some { lhs := l, rhs := r } :=
    DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) { lhs := l, rhs := r }
  rcases hss with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩
  · rw [Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_snd_eq_pack] at hv
    have hnone : DY.Bytes.view? (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack)
        DY.Concat.Concat.SubF = none :=
      DY.BytesView.view?_pack_eq_none _ _
    rw [hnone, hsome] at hv; cases hv
  · rw [(Symbolic.Swarm.CREF.Stage1Kyber.view?_kemRejKey_disjoint sk ct).1, hsome] at hv; cases hv

unseal DY.Bytes in
private theorem kemRejKey_ne_kemEncap_snd_kg (sk ct pk e : DY.Bytes) :
    DY.PQKem.kemRejKey sk ct ≠ (DY.PQKem.kemEncap pk e).2 := by
  intro h
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.SharedSecret.SubF) h
  rw [(Symbolic.Swarm.CREF.Stage1Kyber.view?_kemRejKey_disjoint sk ct).2.2.2.2.2.2.2.2.2.1,
      Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_snd_eq_pack,
      DY.BytesView.view_pack (SubF := DY.PQKem.SharedSecret.SubF) { pk := pk, entropy := e }] at hv
  cases hv

private theorem pqxdhIkm_kemLeaf_eq_kg {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    (hss₁ : KemLeaf ss₁) (hss₂ : KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) : ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have h' := (concat_injective (concat_injective (concat_injective (concat_injective h).2).2).2).2
  cases d₁ <;> cases d₂ <;> dsimp only at h'
  · exact h'
  · exact absurd h' (kemLeaf_ne_concat_kg hss₁)
  · exact absurd h'.symm (kemLeaf_ne_concat_kg hss₂)
  · exact (concat_injective h').2

private theorem pqxdhKdf_rk_inj_kg {m₁ m₂ : DY.Bytes} (h : (pqxdhKdf m₁).rk = (pqxdhKdf m₂).rk) : m₁ = m₂ := by
  unfold pqxdhKdf at h; dsimp only at h
  exact (kdfExtract_injective (kdfExtract_injective h).1).2

private theorem aliceDone_kemSS_of_loggedIkmRk_kg {T : ExecTrace} (hinv : SpqrInv T)
    {ikm : DY.Bytes} (hlog : LoggedIkmRk T false ikm) :
    ∃ (t : Nat) (a₀ b₀ : Participant) (ikA₀ ikB₀ spk₀ pqpk₀ : DY.Bytes)
      (opk₀ : Option DY.Bytes) (ek₀ ct₀ : DY.Bytes) (keys₀ : HandshakeKeys)
      (a₁ b₁ e₁ : DY.Bytes) (d₁ : Option DY.Bytes),
      AliceSlot T t ∧
      T.EventLoggedAt (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5) ∧
      IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) false a₁ b₁ e₁ d₁ ∧
      ikm = pqxdhIkm a₁ b₁ e₁ d₁ (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by
  unfold LoggedIkmRk Symbolic.Swarm.CREF.TR.G1.Spine.LoggedPQEv at hlog
  rcases hlog with ⟨ev, ⟨j, e, hat, rfl⟩, hdone⟩
  cases hev : e.ev
  all_goals rw [hev] at hdone
  case AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ =>
    dsimp only [Symbolic.Swarm.CREF.TR.G1.Spine.DoneIkmRk, Symbolic.Swarm.CREF.TR.G1.Spine.CtKeysIkmR] at hdone
    obtain ⟨pk', ent', a₁, b₁, e₁, d₁, _, hikm₁, hkeys₁, hroles₁⟩ := hdone
    have hevA : T.EventLoggedAt (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) j := by
      rw [DY.Trace.EventLoggedAt_eq_1]
      cases e; dsimp only at hev; subst hev; exact hat
    obtain ⟨t, sA, rfl, hs, -, -, -, hag, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hevA
    have hkeys₂ : ∃ (a₂ b₂ e₂ : DY.Bytes) (d₂ : Option DY.Bytes),
        keys₀ = pqxdhKdf (pqxdhIkm a₂ b₂ e₂ d₂ (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2) := by
      rcases hk : DY.PQKem.kemEncap pqpk₀ (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32) with ⟨c₀, s₀⟩
      unfold DY.Libsignal.PQXDH.aliceAgreement at hag
      rw [hk] at hag; simp only [Prod.mk.injEq] at hag
      have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
      rw [hrnd] at hk
      have hs₀ : s₀ = (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by rw [hk]
      exact ⟨_, _, _, _, hs₀ ▸ hag.2⟩
    obtain ⟨a₂, b₂, e₂, d₂, hkeys₂⟩ := hkeys₂
    have hikm_eq := pqxdhKdf_rk_inj_kg
      ((congrArg HandshakeKeys.rk (hikm₁ ▸ hkeys₁)).symm.trans (congrArg HandshakeKeys.rk hkeys₂))
    have hss_eq := pqxdhIkm_kemLeaf_eq_kg (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) hikm_eq
    exact ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁,
      hs, hevA, hroles₁, hss_eq ▸ hikm₁⟩
  all_goals cases hdone

private theorem bobSide_kemSS_of_loggedOrBobIkmRk_kg {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} (hinv : SpqrInv (runTraceN ks ss)) (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss))
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx, (runTraceN ks ss).EventLoggedAt
        (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceN ks ss))
    {ikm : DY.Bytes} (hB : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x true ikm) :
    ∃ (a₂ b₂ e₂ : DY.Bytes) (d₂ : Option DY.Bytes) (ss₂ : DY.Bytes), IkmRoleHoles (IkAt (runTraceN ks ss))
        (SpkAt (runTraceN ks ss))
        (OpkAt (runTraceN ks ss))
        (EkAt (runTraceN ks ss)) true a₂ b₂ e₂ d₂ ∧
      KemLeaf ss₂ ∧
      ikm = pqxdhIkm a₂ b₂ e₂ d₂ ss₂ ∧
      ((∃ pk₂ ent₂, ss₂ = (DY.PQKem.kemEncap pk₂ ent₂).2 ∧ (ent₂.AttackerKnows (runTraceN ks ss) ∨
            (DY.PQKem.kemEncap pk₂ ent₂).1.AttackerKnows (runTraceN ks ss))) ∨
        (∃ sk₂ ct₂, ss₂ = DY.PQKem.kemRejKey sk₂ ct₂)) := by
  rcases hB with hlog | ⟨_, hbob⟩
  · unfold LoggedIkmRk Symbolic.Swarm.CREF.TR.G1.Spine.LoggedPQEv at hlog
    rcases hlog with ⟨ev, ⟨j, e, hat, rfl⟩, hdone⟩
    cases hev : e.ev
    all_goals rw [hev] at hdone
    case BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁ =>
      dsimp only [Symbolic.Swarm.CREF.TR.G1.Spine.DoneIkmRk, Symbolic.Swarm.CREF.TR.G1.Spine.CtKeysIkmR] at hdone
      obtain ⟨ss₂, a₂, b₂, e₂, d₂, hleaf₂, hikm₂, hkeys₁, hroles₂⟩ := hdone
      have hevB : (runTraceN ks ss).EventLoggedAt
          (PQXDHEvent.BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁) j := by
        rw [DY.Trace.EventLoggedAt_eq_1]
        cases e; dsimp only at hev; subst hev; exact hat
      obtain ⟨sB, sS, pqsk, o, ss₀, -, -, -, -, -, -, -, -, -, hss₀, hkeys₀, -⟩ :=
        hinv.bobDone _ _ _ _ _ _ _ _ _ _ j hevB
      rw [hss₀] at hkeys₀
      have hikm_eq := pqxdhKdf_rk_inj_kg
        ((congrArg HandshakeKeys.rk (hikm₂ ▸ hkeys₁)).symm.trans (congrArg HandshakeKeys.rk hkeys₀))
      cases hd : errToOption (DY.PQKem.kemDecap pqsk ct₁) with
      | none =>
        rw [hd] at hikm_eq; dsimp only [Option.getD] at hikm_eq
        have hss₂_eq := pqxdhIkm_kemLeaf_eq_kg hleaf₂ (.inr ⟨pqsk, ct₁, rfl⟩) hikm_eq
        exact ⟨a₂, b₂, e₂, d₂, ss₂, hroles₂, hleaf₂, hikm₂, .inr ⟨pqsk, ct₁, hss₂_eq⟩⟩
      | some s =>
        obtain ⟨ent₂, hct_eq, hs_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hd
        rw [hd] at hikm_eq; dsimp only [Option.getD] at hikm_eq; rw [hs_eq] at hikm_eq
        have hss₂_eq := pqxdhIkm_kemLeaf_eq_kg hleaf₂ (.inl ⟨_, _, rfl⟩) hikm_eq
        have hct_ak := hbob_ct_ak _ _ _ _ _ _ _ _ _ _ j hevB
        rw [hct_eq] at hct_ak
        exact ⟨a₂, b₂, e₂, d₂, ss₂, hroles₂, hleaf₂, hikm₂, .inl ⟨DY.PQKem.kemPk pqsk, ent₂, hss₂_eq, Or.inr hct_ak⟩⟩
    all_goals cases hdone
  · obtain ⟨a₂, b₂, e₂, d₂, ss₂, hikm₂, hroles₂, hleaf₂⟩ := bobPreKeyIkmKg_roleHoles hwf hnc hopk_valid hbob
    have hss₂_eq : ss₂ = bobKemShareKg pqskTerm x.ct :=
      pqxdhIkm_kemLeaf_eq_kg hleaf₂ (kemLeaf_bobKemShareKg pqskTerm x.ct) (hikm₂.symm.trans hbob)
    subst hss₂_eq
    cases hd : errToOption (DY.PQKem.kemDecap pqskTerm x.ct) with
    | none =>
      exact ⟨a₂, b₂, e₂, d₂, bobKemShareKg pqskTerm x.ct, hroles₂, kemLeaf_bobKemShareKg pqskTerm x.ct,
        hikm₂, .inr ⟨pqskTerm, x.ct, by unfold bobKemShareKg; rw [hd]; rfl⟩⟩
    | some ss' =>
      obtain ⟨ent₂, hct_eq, hss'_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hd
      have hct_ak := hx_ct_ak; rw [hct_eq] at hct_ak
      exact ⟨a₂, b₂, e₂, d₂, bobKemShareKg pqskTerm x.ct, hroles₂, kemLeaf_bobKemShareKg pqskTerm x.ct,
        hikm₂, .inl ⟨DY.PQKem.kemPk pqskTerm, ent₂,
          by unfold bobKemShareKg; rw [hd, Option.getD, hss'_eq], Or.inr hct_ak⟩⟩

private theorem aliceBob_kemLeaf_eq_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {T : ExecTrace} (hinv : SpqrInv T)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows T → e.AttackerKnows T ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    {t : Nat} {a₀ b₀ : Participant} {ikA₀ ikB₀ spk₀ pqpk₀ : DY.Bytes}
    {opk₀ : Option DY.Bytes} {ek₀ ct₀ : DY.Bytes} {keys₀ : HandshakeKeys} {ss₂ : DY.Bytes} (hs : AliceSlot T t)
    (hevA : T.EventLoggedAt (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5))
    (h32 : (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    (hB_ss : (∃ pk₂ ent₂, ss₂ = (DY.PQKem.kemEncap pk₂ ent₂).2 ∧
        (ent₂.AttackerKnows T ∨ (DY.PQKem.kemEncap pk₂ ent₂).1.AttackerKnows T)) ∨
      (∃ sk₂ ct₂, ss₂ = DY.PQKem.kemRejKey sk₂ ct₂))
    (hsh : (gamma' interp S g (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2).shape =
      (gamma' interp S g ss₂).shape) :
    (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 = ss₂ := by
  obtain ⟨pk₂', e₂', hu_eq, _, _, he_sh⟩ :=
    Symbolic.Swarm.CREF.Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 interp S g h32 hsh.symm
  rcases hB_ss with ⟨pk₂, ent₂, rfl, hB_ak⟩ | ⟨sk₂, ct₂, rfl⟩
  · obtain ⟨_, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_snd_inj hu_eq
    have hsz : (32 : Nat) ≠ 0 := by decide
    rw [(Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g (randTerm (t + 1) 32) hsz).mpr rfl] at he_sh
    have hent_eq : ent₂ = randTerm (t + 1) 32 :=
      (Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g ent₂ hsz).mp he_sh
    subst hent_eq
    have hnot_pub := Symbolic.Swarm.COMPOSED.CompInv.not_pub_coins_of_spqrInv hinv hs
    have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
    rw [hrnd] at hnot_pub
    rcases hB_ak with hent_ak | hct_ak
    · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
    · rcases henc_inv pk₂ (randTerm (t + 1) 32) hct_ak with hent_ak |
        ⟨t', a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hevA', rfl, hr_eq⟩
      · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
      · have ht_eq : t = t' := by
          have := randTerm32_injective hr_eq; omega
        subst ht_eq
        have hev_eq := Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.evAt_unique hevA hevA'
        injection hev_eq with _ _ _ _ _ hpq _ _ _ _; rw [hpq]
  · exact absurd hu_eq (kemRejKey_ne_kemEncap_snd_kg sk₂ ct₂ pk₂' e₂')

private theorem loggedOrBobIkmRkKg_kemSS_eq
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss)) (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceN ks ss) →
      e.AttackerKnows (runTraceN ks ss) ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys, (runTraceN ks ss).EventLoggedAt
          (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx, (runTraceN ks ss).EventLoggedAt
        (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceN ks ss))
    {a b e : DY.Bytes} {d : Option DY.Bytes} {ss₁ ss₂ : DY.Bytes}
    (hA : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x false (pqxdhIkm a b e d ss₁))
    (hB : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x true (pqxdhIkm a b e d ss₂))
    (hsh : (gamma' interp S g ss₁).shape = (gamma' interp S g ss₂).shape) :
    ss₁ = ss₂ := by
  have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (runTraceN ks ss) hreach
  have hA_log : LoggedIkmRk (runTraceN ks ss) false (pqxdhIkm a b e d ss₁) := by
    rcases hA with hlog | ⟨hfalse, _⟩
    · exact hlog
    · cases hfalse
  obtain ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁,
    hs, hevA, hroles₁, hikm₁⟩ := aliceDone_kemSS_of_loggedIkmRk_kg hinv hA_log
  obtain ⟨a₂, b₂, e₂, d₂, ss₂', hroles₂, hleaf₂, hikm₂, hB_ss⟩ :=
    bobSide_kemSS_of_loggedOrBobIkmRk_kg hwf hnc hopk_valid hinv hx_ct_ak hbob_ct_ak hB
  unfold pqxdhIkm at hikm₁ hikm₂
  have htail₁ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₁).2).2).2).2
  have htail₂ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₂).2).2).2).2
  cases d with
  | some v =>
    cases d₁ with
    | none =>
      dsimp only at htail₁; exact absurd htail₁.symm (kemLeaf_ne_concat_kg (.inl ⟨_, _, rfl⟩))
    | some x₁ =>
      cases d₂ with
      | none =>
        dsimp only at htail₂; exact absurd htail₂.symm (kemLeaf_ne_concat_kg hleaf₂)
      | some x₂ =>
        dsimp only at htail₁ htail₂
        have hss₁ := (concat_injective htail₁).2
        have hss₂ := (concat_injective htail₂).2
        rw [hss₁, hss₂] at hsh ⊢
        exact aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs) hB_ss hsh
  | none =>
    cases d₁ <;> cases d₂ <;> dsimp only at htail₁ htail₂
    · rw [htail₁, htail₂] at hsh ⊢
      exact aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs) hB_ss hsh
    · rw [htail₁, htail₂] at hsh
      exact absurd hsh (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g (.inl ⟨_, _, rfl⟩))
    · rw [htail₁, htail₂] at hsh
      exact absurd hsh.symm (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g hleaf₂)
    · rename_i x₁ x₂
      rw [htail₁, htail₂] at hsh ⊢
      obtain ⟨hx_sh, hss_sh⟩ := Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_concat_inj interp S g hsh
      have hss_eq := aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs) hB_ss hss_sh
      obtain ⟨pk₁', t_ek, rfl, hek⟩ := hroles₁.2.2.2 x₁ rfl
      obtain ⟨pk₂', t_opk, rfl, hopk⟩ := hroles₂.2.2.2 x₂ rfl
      have hne_t : t_ek ≠ t_opk := fun h =>
        Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false (runTraceN ks ss) t_ek hek (h ▸ hopk)
      have hx_eq := Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_dh_randTerm32_shape_eq_of_ne
        interp S g pk₁' pk₂' t_ek t_opk hne_t hx_sh
      rw [hx_eq, hss_eq]

private theorem oppParity_of_spineRk_bobKg (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss)) (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {b' c' : Bool} {u' v' : DY.Bytes} (hu' : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) b' u')
    (hv' : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) c' v')
    (hsh : (gamma' interp S g u').shape = (gamma' interp S g v').shape) (hp : (b' ^^ c') = true) :
    u' = v' :=
  Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_shape_eq_of_spineRk interp S g
    (Symbolic.Swarm.CREF.TR.G1.Spine.ikAt_spkAt_false (runTraceN ks ss)) (ekAt_ikAt_false (runTraceN ks ss))
    (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_spkAt_false (runTraceN ks ss))
    (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false (runTraceN ks ss))
    (fun _ _ => loggedOrBobIkmRkKg_roleHoles hwf hnc hopk_valid) (fun c₁ c₂ _ _ _ _ ss₁ ss₂ _ hB₁ hB₂ hc hss_sh => by
      have henc : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceN ks ss) →
          e.AttackerKnows (runTraceN ks ss) ∨
          ∃ t a b ikA ikB spk pqpk opk ek ct keys, (runTraceN ks ss).EventLoggedAt
              (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
            pk = pqpk ∧ e = randTerm (t + 1) 32 :=
        fun _ _ => Symbolic.Swarm.CREF.TR.G1.Spine.kemEncap_fst_attackerKnows_inv hreach
      have hbob : ∀ b a ikB ikA spk pqpk opk ek ct keys idx, (runTraceN ks ss).EventLoggedAt
            (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
          ct.AttackerKnows (runTraceN ks ss) :=
        fun _ _ _ _ _ _ _ _ _ _ _ hev =>
          (Symbolic.Swarm.CREF.TR.G1.Spine.bobDone_ct_pqpk_attackerKnows_of_reachable hreach hev).1
      cases c₁ <;> cases c₂ <;> try cases hc
      · exact loggedOrBobIkmRkKg_kemSS_eq interp hwf S g hnc hopk_valid hreach hx_ct_ak
          halice_len32 henc hbob hB₁ hB₂ hss_sh
      · exact (loggedOrBobIkmRkKg_kemSS_eq interp hwf S g hnc hopk_valid hreach hx_ct_ak
          halice_len32 henc hbob hB₂ hB₁ hss_sh.symm).symm)
    hu' hv' hsh hp

/-! ### 5B.1 Case A: Attacker-Known Receive Seed (`rpkKg_seed_ak_exactRep`) -/

unseal DY.Bytes in
private instance subTrWire0Kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (DY.Libsignal.Composed.Refinement.concretizeTrWire g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, DY.Libsignal.Composed.Refinement.allFuns, DY.Libsignal.Composed.Refinement.trWireFuns,
      DY.Bytes.PartialFunction.combine_eq]; rfl⟩

private theorem gamma_trWireMsg_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    gamma interp S g (DY.TrWire.trWireMsg v rk c pc ct pq ev) = trWireBytes
        (g.addr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) ev
        ⟨v.toNat, gamma interp S g rk, c.toNat, pc.toNat, gamma interp S g ct⟩
        (gamma interp S g pq) := by
  unfold DY.TrWire.trWireMsg gamma gamma'
  show (((⟨v, rk, c, pc, ct, pq, ev⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeTrWire g) (concretizeAll interp S g)]
  rfl

private theorem parseTrSignalMsg_concat_trWireMsg_kg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) (mac : DY.Bytes)
    (hmac : mac.length = DY.Trunc.trunc8Length) :
    let wire := DY.TrWire.trWireMsg v rk c pc ct pq ev
    parseTrSignalMsg (DY.Concat.concat wire mac) =
      some { wire := wire, mac := mac, version := v % 16, ratchetKey := rk,
             counter := c, ciphertext := ct, pqRatchet := pq } := by
  intro wire; unfold parseTrSignalMsg
  have hlen : (DY.Concat.concat wire mac).length - DY.Trunc.trunc8Length = wire.length := by
    rw [DY.Concat.length_concat, hmac]; omega
  rw [hlen, DY.Concat.split_concat]
  simp [Bind.bind, Pure.pure, wire, DY.TrWire.trWireMsgFields?_trWireMsg]

private theorem rpkKg_exists_trWire_rep_with_pqTerm
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : HwBytes) (parsed : SignalMessage)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) (rk_term ct_term pq_term : DY.Bytes)
    (hrk_knows : rk_term.AttackerKnows T) (hct_knows : ct_term.AttackerKnows T) (hpq_knows : pq_term.AttackerKnows T)
    (hrk_gamma : gamma interp S g rk_term = parsed.senderRatchetKey.bytes.toList)
    (hct_gamma : gamma interp S g ct_term = parsed.ciphertext) :
    ∃ (v : DY.TrWire.EncodingVariation),
      let wire' := DY.TrWire.trWireMsg (UInt8.ofBitVec parsed.messageVersion) rk_term
        (UInt32.ofBitVec parsed.counter) (UInt32.ofBitVec parsed.previousCounter)
        ct_term pq_term v
      v ≠ DY.TrWire.canonicalVariation ∧
      wire'.AttackerKnows T ∧
      gamma interp S g wire' = b.take (b.length - 8) ∧
      (b.drop (b.length - 8)).length = DY.Trunc.trunc8Length ∧
      b = gamma interp S g wire' ++ b.drop (b.length - 8) ∧
      ∀ (mac_term : DY.Bytes), mac_term.AttackerKnows T → mac_term.length = DY.Trunc.trunc8Length →
        gamma interp S g mac_term = b.drop (b.length - 8) →
        spqrHeadedKg mac_term = false →
        let t' := DY.Concat.concat wire' mac_term
        let msg' : TRSignalMsg :=
          { wire := wire'
            mac := mac_term
            version := UInt8.ofBitVec parsed.messageVersion % 16
            ratchetKey := rk_term
            counter := UInt32.ofBitVec parsed.counter
            ciphertext := ct_term
            pqRatchet := pq_term }
        t'.AttackerKnows T ∧
        gamma interp S g t' = b ∧
        parseTrSignalMsg t' = some msg' ∧
        msg'.version.toNat = parsed.messageVersion.toNat ∧
        msg'.ratchetKey = rk_term ∧
        msg'.counter.toNat = parsed.counter.toNat ∧
        msg'.ciphertext = ct_term ∧
        msg'.pqRatchet = pq_term := by
  obtain ⟨v, f, mac, hv_ne, hb, hmac_len, _, hv4, _, _, _, hver_m, hrk_m, hctr_m, hpc_m, hct_m⟩ :=
    DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform b parsed hTryFrom
  refine ⟨v, ?_⟩
  intro wire'
  have hwire_knows : wire'.AttackerKnows T :=
    DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _ hrk_knows hct_knows hpq_knows
  have hrk_f : gamma interp S g rk_term = f.ratchetKey := hrk_gamma.trans hrk_m
  have hct_f : gamma interp S g ct_term = f.ciphertext := hct_gamma.trans hct_m
  have hf_eq : (⟨(UInt8.ofBitVec parsed.messageVersion).toNat, gamma interp S g rk_term,
        (UInt32.ofBitVec parsed.counter).toNat, (UInt32.ofBitVec parsed.previousCounter).toNat,
        gamma interp S g ct_term⟩ : DY.Libsignal.Refinement.WireFields) = f := by
    cases f
    simp only [UInt8.toNat_ofBitVec, UInt32.toNat_ofBitVec]
    dsimp only at hver_m hrk_f hctr_m hpc_m hct_f
    rw [hver_m, hrk_f, hctr_m, hpc_m, hct_f]
  have hwire_gamma : gamma interp S g wire' = trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    dsimp only [wire']
    rw [gamma_trWireMsg_kg, hf_eq]
  have hb_inst : b = trWireBytes (g.addr wire') v f (gamma interp S g pq_term) ++ mac :=
    hb (g.addr wire') (gamma interp S g pq_term)
  have hmac_len8 : mac.length = 8 := hmac_len
  have htake : b.take (b.length - 8) = trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]
    exact List.take_left' rfl
  have hdrop : b.drop (b.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]
    exact List.drop_left' rfl
  have hwire_take : gamma interp S g wire' = b.take (b.length - 8) := hwire_gamma.trans htake.symm
  have hdrop_len : (b.drop (b.length - 8)).length = DY.Trunc.trunc8Length := by
    rw [hdrop, hmac_len8]; rfl
  have hb_split : b = gamma interp S g wire' ++ b.drop (b.length - 8) := by
    rw [hwire_gamma, hdrop, ← hb_inst]
  refine ⟨hv_ne, hwire_knows, hwire_take, hdrop_len, hb_split, ?_⟩
  intro mac_term hmac_knows hmac_sym_len hmac_gamma _ t' msg'
  have ht'_knows : t'.AttackerKnows T := DY.Concat.attacker_knows_concat _ _ _ hwire_knows hmac_knows
  have ht'_gamma : gamma interp S g t' = b := by
    dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.gamma_concat, hmac_gamma, ← hb_split]
  have hparse : parseTrSignalMsg t' = some msg' :=
    parseTrSignalMsg_concat_trWireMsg_kg
      (UInt8.ofBitVec parsed.messageVersion) rk_term (UInt32.ofBitVec parsed.counter)
      (UInt32.ofBitVec parsed.previousCounter) ct_term pq_term v mac_term hmac_sym_len
  have hver_eq : msg'.version.toNat = parsed.messageVersion.toNat := by
    dsimp only [msg']
    rw [UInt8.toNat_mod, UInt8.toNat_ofBitVec]
    change parsed.messageVersion.toNat % 16 = parsed.messageVersion.toNat
    omega
  exact ⟨ht'_knows, ht'_gamma, hparse, hver_eq, rfl, UInt32.toNat_ofBitVec, rfl, rfl⟩

private theorem rpkKg_forged_exactRep_of_ek {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c'_orig : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x') (hx' : x' ∈ preKeyRepresentationsOnKeygen
      interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'_orig))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    {ek_x : DY.Bytes} {c0 : RecvChain} {st0 salt0 seed0 : DY.Bytes} (hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss))
    (hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek) (hek_x_can : isCanonicalKey ek_x = true)
    (hcmk0 : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩) msg')
      msg'.counter = some (seed0, c0))
    (hspqr0 : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).pqr
        spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (st0, salt0))
    (hseed_x_ak : seed0.AttackerKnows (runTraceN ks ss)) :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c' : RecvChain) (spqr' salt seed pqSalt m : DY.Bytes), x.ct = x'.ct ∧
      x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b ∧
      isCanonicalKey x.ek = true ∧
      parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        spqrB2A) msg.pqRatchet (preKeySpqrIndex q) = some (spqr', salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∧
      errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interp S g m = pt := by
  let tr := runTraceN ks ss
  have hx'_mem := hx'
  obtain ⟨_, hct_ak, hmsg_ak, ⟨p₁, hp₁, hbase₁, hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
    p₀, hp₀, ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩ := hx'
  cases hc.parse_eq.symm.trans hp₁
  cases hc.parse_eq.symm.trans hp₀
  rw [hparse] at hparse₀; injection hparse₀ with hmsg₀_eq; subst hmsg₀_eq
  let x₀ : PreKeyRepKg := ⟨ek_x, x'.ct, x'.msg⟩
  have hx₀ : x₀ ∈ preKeyRepresentationsOnKeygen interp ks S g tr b :=
    ⟨hek_x_ak, hct_ak, hmsg_ak, ⟨q, hc.parse_eq, by dsimp [x₀]; rw [hek_x_gam]; exact hbase₁,
        hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      q, hc.parse_eq, ⟨msg', hparse, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩
  have hnk₀ : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x₀ :=
    (kyberMismatchOnKeygen_congr_ct (x := x₀) (y := x') rfl).not.mpr hnk
  obtain ⟨c'_a, st'_a, salt'_a, seed'_a, hcmk'_a, hspqr'_a, hsalt'_g, hseed'_g, _, hmac_T_gamma,
    hdec_wire⟩ := rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc hnk hx'_mem hparse
  rw [hcmk'] at hcmk'_a; rcases Prod.mk.inj (Option.some.inj hcmk'_a) with ⟨rfl, rfl⟩
  rw [hspqr'] at hspqr'_a; rcases Prod.mk.inj (Option.some.inj hspqr'_a) with ⟨rfl, rfl⟩
  obtain ⟨c0_a, st0_a, salt0_a, seed0_a, hcmk0_a, hspqr0_a, _, hseed0_g, _, _, _⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc hnk₀ hx₀ hparse
  rw [hcmk0] at hcmk0_a; rcases Prod.mk.inj (Option.some.inj hcmk0_a) with ⟨rfl, rfl⟩
  rw [hspqr0] at hspqr0_a; rcases Prod.mk.inj (Option.some.inj hspqr0_a) with ⟨rfl, rfl⟩
  let pqSalt := litOf (gamma interp S g salt')
  let m := litOf pt
  let ct_term := DY.SymEnc.symEnc (trMsgKeys pqSalt seed0).cipherKey (trMsgKeys pqSalt seed0).iv m
  have hpqSalt_ak : pqSalt.AttackerKnows tr := knows_litOf _ _
  have hpqSalt_gam : gamma interp S g pqSalt = gamma interp S g salt' := gamma_litOf interp S g _
  have hseed_eq_gam : gamma interp S g seed0 = gamma interp S g seed' := hseed0_g.trans hseed'_g.symm
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    Symbolic.Swarm.CREF.TR.G1.gamma_trMsgKeys_eq_of_gamma_eq interp S g hpqSalt_gam hseed_eq_gam
  have hprk_kn : (DY.Libsignal.TripleRatchet.hmac pqSalt seed0).AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hpqSalt_ak hseed_x_ak
  have hinfo_kn : (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys").AttackerKnows tr :=
    DY.Literal.attacker_knows_literalToBytes _ _
  have hck_kn : (trMsgKeys pqSalt seed0).cipherKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn
      (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _))
  have hmk_kn : (trMsgKeys pqSalt seed0).macKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn (DY.Concat.attacker_knows_concat _ _ _ hck_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hiv_kn : (trMsgKeys pqSalt seed0).iv.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn (DY.Concat.attacker_knows_concat _ _ _ hmk_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hct_kn : ct_term.AttackerKnows tr :=
    DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn (knows_litOf pt _)
  have hwire'_kn : msg'.wire.AttackerKnows tr :=
    (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).2
  obtain ⟨tw₀, _, _, hpack, hrk_eq, _, hpq_eq⟩ := Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_unpack_c hparse
  have hpack_wire : msg'.wire = DY.TrWire.trWireMsg tw₀.version tw₀.senderRatchetKey
      tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation := hpack
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args tw₀.version tw₀.senderRatchetKey
    tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation tr
    (hpack_wire ▸ hwire'_kn)
  have hck_len : (gamma interp S g (trMsgKeys salt' seed').cipherKey).length = 32 := by
    unfold trMsgKeys hkdfBlock1 DY.Libsignal.TripleRatchet.hmac
    rw [gamma_kdfExtract_tr]
    exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hiv_len32 : (gamma interp S g (trMsgKeys salt' seed').iv).length = 32 := by
    unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock3 DY.Libsignal.TripleRatchet.hmac
    rw [gamma_kdfExtract_tr]
    exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hiv_len : ((gamma interp S g (trMsgKeys salt' seed').iv).take 16).length = 16 := by
    rw [List.length_take, hiv_len32]; decide
  have hct_gam : gamma interp S g ct_term = q.inner.ciphertext := by
    rw [← hct₀]; dsimp only [ct_term, m]
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, gamma_litOf, hck_gam, hiv_gam,
      hcontracts.1.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hdec_wire, Option.getD_some]
  obtain ⟨v, _, hwire_forged_kn, hwire_forged_take, _, _, hforged⟩ :=
    rpkKg_exists_trWire_rep_with_pqTerm interp S g tr q.message q.inner hc.tryFrom_ok
      msg'.ratchetKey ct_term msg'.pqRatchet (hrk_eq ▸ hargs₀.1) hct_kn (hpq_eq ▸ hargs₀.2.2) hrk₀ hct_gam
  let wire_forged := DY.TrWire.trWireMsg (UInt8.ofBitVec q.inner.messageVersion)
    msg'.ratchetKey (UInt32.ofBitVec q.inner.counter)
    (UInt32.ofBitVec q.inner.previousCounter) ct_term msg'.pqRatchet v
  let mac_forged := computeMac (trMsgKeys pqSalt seed0).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) wire_forged
  have hPeerK : (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))).AttackerKnows tr :=
    DY.Concat.attacker_knows_concat _ _ _ (DY.Literal.attacker_knows_literalToBytes _ _)
      (attackerKnows_of_at?_network (runTraceN_at?_2 hwf ss))
  have hMyK : (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))).AttackerKnows tr :=
    DY.Concat.attacker_knows_concat _ _ _ (DY.Literal.attacker_knows_literalToBytes _ _)
      (attackerKnows_of_at?_network (runTraceN_at?_7 hwf ss))
  have hmac_forged_kn : mac_forged.AttackerKnows tr :=
    DY.Trunc.attacker_knows_trunc8 _ _ (DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hmk_kn
        (DY.Concat.attacker_knows_concat _ _ _ hPeerK (DY.Concat.attacker_knows_concat _ _ _ hMyK hwire_forged_kn)))
  have hmac_forged_len : mac_forged.length = DY.Trunc.trunc8Length :=
    Symbolic.Swarm.CREF.TR.G1.length_computeMac_tr _ _ _ _
  have hmac_forged_gam : gamma interp S g mac_forged = q.message.drop (q.message.length - 8) := by
    rw [← hm₀, ← hmac_T_gamma]; dsimp only [mac_forged]
    unfold computeMac DY.Libsignal.TripleRatchet.hmac
    rw [Symbolic.Swarm.CREF.TR.gamma_trunc8, Symbolic.Swarm.CREF.TR.gamma_trunc8,
      gamma_kdfExtract_tr, gamma_kdfExtract_tr,
      Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat,
      Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat,
      hmk_gam, hwire_forged_take.trans hw₀.symm]
  have hmac_forged_spqr : spqrHeadedKg mac_forged = false := by
    dsimp only [mac_forged, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8, spqrHeadedKg]
    simp only [DY.Bytes.view?_pack_cross]; rfl
  obtain ⟨ht_forged_kn, ht_forged_gam, hparse_forged, hver_forged, _, hctr_forged, _, _⟩ :=
    hforged mac_forged hmac_forged_kn hmac_forged_len hmac_forged_gam hmac_forged_spqr
  let t_forged := DY.Concat.concat wire_forged mac_forged
  let msg_forged : TRSignalMsg :=
    { wire := wire_forged
      mac := mac_forged
      version := UInt8.ofBitVec q.inner.messageVersion % 16
      ratchetKey := msg'.ratchetKey
      counter := UInt32.ofBitVec q.inner.counter
      ciphertext := ct_term
      pqRatchet := msg'.pqRatchet }
  have hctr_eq : UInt32.ofBitVec q.inner.counter = msg'.counter :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hctr_forged.trans hcnt₀.symm))
  let x : PreKeyRepKg := ⟨ek_x, x'.ct, t_forged⟩
  have hcmk_x : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg_forged)
      msg_forged.counter = some (seed0, c0) := by
    change consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x₀) msg')
      (UInt32.ofBitVec q.inner.counter) = some (seed0, c0)
    rw [hctr_eq]; exact hcmk0
  have hspqr_x : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
      spqrB2A) msg_forged.pqRatchet (preKeySpqrIndex q) =
      some (st0, salt0) := hspqr0
  refine ⟨x, msg_forged, c0, st0, salt0, seed0, pqSalt, m, rfl, ⟨hek_x_ak, hct_ak, ht_forged_kn,
      ⟨q, hc.parse_eq, by dsimp [x]; rw [hek_x_gam]; exact hbase₁,
        hkyb₁, ht_forged_gam.symm, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      q, hc.parse_eq, ⟨msg_forged, hparse_forged, hwire_forged_take, hmac_forged_gam,
        hmac_forged_spqr, hct_gam, hrk₀, hpq₀, hctr_forged, hver_forged⟩⟩,
    hek_x_can, hparse_forged, hlow', hcmk_x, hspqr_x, hpqSalt_ak, rfl, ?_,
    gamma_litOf interp S g pt⟩
  dsimp only [msg_forged, ct_term]
  rw [DY.SymEnc.symDec_symEnc]; rfl

private theorem rpkKg_not_spineRk_keys_rk_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) :
    ¬ SpineRk (LoggedIkmRk (runTraceN ks ss)) false (bobHandshakeKeysKg pqskTerm opkTerm? x').rk := by
  intro hrk
  have hlog : LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_pqxdhKdf_rk_inv interp S g hrk
  obtain ⟨a, b, e, d, ss_k, hm, hroles, _⟩ := loggedIkmRk_roleHoles hlog
  have hb : agree x'.ek (randTerm 5 32) = b := by
    unfold pqxdhIkm at hm
    exact (concat_injective (concat_injective (concat_injective hm).2).2).1
  obtain ⟨_, ⟨pk', t, hbdh, hek⟩, _, _⟩ := hroles
  have hikAt : IkAt (runTraceN ks ss) 5 := ikAt_bob_runTraceN hwf hnc
  have hdh : DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x'.ek) (randTerm 5 32) =
      DY.DiffieHellman.dh pk' (randTerm t 32) := by
    rw [← hbdh, ← hb]; rfl
  have hne_t : 5 ≠ t := fun h =>
    ekAt_ikAt_false _ t hek (h ▸ hikAt)
  have hek_dhPk := Symbolic.Swarm.CREF.G1bAux.dh_eq_dh_of_ne hne_t hdh
  rw [hek_dhPk] at hv
  dsimp only [DY.DiffieHellman.dhPk] at hv
  rw [DY.BytesView.view_pack] at hv; cases hv

private theorem rpkKg_not_spineRk_bobChain_ckOut_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) (j : Nat) (b : Bool) :
    ¬ SpineRk (LoggedIkmRk (runTraceN ks ss)) true (ckOut b (chainKeyAt
          (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey (randTerm 10 32)).2 j)) := by
  intro hsp
  have hsp_ck : SpineRk (LoggedIkmRk (runTraceN ks ss)) true (chainKeyAt
        (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey (randTerm 10 32)).2 j) := by
    cases b
    · exact hsp
    · exact Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfCk_snd_inv interp S g hsp
  have hsp_cc := spineRk_of_chainKeyAt interp S g j hsp_ck
  obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g hsp_cc
  exact rpkKg_not_spineRk_keys_rk_of_view_none interp S g hwf hnc hv hrk

private theorem rpkKg_peel_bobQ_of_recvChainSpine
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {c : RecvChain} (hc_sp : Symbolic.Swarm.CREF.TR.G1.RecvChainSpine (runTraceN ks ss) c)
    (b_u : Bool) {s₁ i₁ : DY.Bytes} (hQ : (∃ (j : Nat) (b : Bool), DY.KdfExtract.kdfExtract s₁ i₁ = ckOut b
          (chainKeyAt (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
              (randTerm 10 32)).2 j)) ∨
      DY.KdfExtract.kdfExtract s₁ i₁ = (bobHandshakeKeysKg pqskTerm opkTerm? x').rk)
    (hu_c : DY.KdfExtract.kdfExtract s₁ i₁ = ckOut b_u c.chainKey) :
    s₁.AttackerKnows (runTraceN ks ss) ∧ i₁.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  rcases hc_sp with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ |
      ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j_u, hcj, _⟩
  · obtain ⟨p', st', i', j', hst', hcks, _⟩ := hH
    have hsp0 : SpineRk (LoggedIkmRk (runTraceN ks ss)) true (createChain rk' c.ratchetKey (randTerm t 32)).2 :=
      spineRk_of_chainKeyAt interp S g j' (hcks ▸ (spStateRk_of_trStoredAt (traceOkR_runTraceN hnc) hst').cks)
    have hsp_u := spineRk_ckOut b_u (spineRk_chainKeyAt hsp0 j_u)
    rw [← hcj] at hsp_u
    rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · rw [← hu_c, hv_eq] at hsp_u
      exact False.elim (rpkKg_not_spineRk_bobChain_ckOut_of_view_none interp S g hwf hnc msg' hv j_v b_v hsp_u)
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, createChain_snd_eq] at heq
      have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [hrk_eq] at heq
      exact absurd heq (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj, createChain_snd_eq] at hu_c
    obtain ⟨s'', i'', hsplit, hs'', hi''⟩ := Symbolic.Swarm.CREF.CliPure.ckOut_hkdfBlock2_split_of_ak hprk b_u j_u
    obtain ⟨rfl, rfl⟩ := kdfExtract_injective (hu_c.trans hsplit)
    exact ⟨hs'', hi''⟩
  · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, pqxdhKdf_ck_eq, createChain_snd_eq] at heq
      have hroot := (Symbolic.Swarm.CREF.CliPure.ckOut_align heq).2.2
      have hlbl := (Symbolic.Swarm.CREF.CliPure.hkdfBlock2_inj hroot).2
      exact absurd hlbl.symm (shape_lit_wr_ne_pq interp S g)
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, pqxdhKdf_ck_eq] at heq
      have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [hrk_eq] at heq
      exact absurd heq (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

private theorem rpkKg_peel_bobQ_of_view_none (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) {s₁ i₁ : DY.Bytes}
    (hu : (DY.KdfExtract.kdfExtract s₁ i₁).AttackerKnows (runTraceN ks ss)) (hQ : (∃ (j : Nat) (b : Bool),
      DY.KdfExtract.kdfExtract s₁ i₁ = ckOut b (chainKeyAt
            (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey (randTerm 10 32)).2 j)) ∨
      DY.KdfExtract.kdfExtract s₁ i₁ = (bobHandshakeKeysKg pqskTerm opkTerm? x').rk)
    (h7 : ∀ b1, (gamma' interp S g (DY.Concat.concat b1 (DY.Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape) :
    s₁.AttackerKnows (runTraceN ks ss) ∧ i₁.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  obtain ⟨s', i', hu_eq, _, hi, hprov⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.peel_outer interp S g hreach hu rfl
  obtain ⟨rfl, rfl⟩ := kdfExtract_injective hu_eq.symm
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases hH with ⟨me, st, idx, hst, hu_eq | hu_eq | ⟨c, hc, hu_eq⟩⟩ |
        ⟨k, ses, pk, n, rIdx, src, hev⟩
    · obtain ⟨prk, hrk⟩ := Symbolic.Swarm.CREF.CliPure.stored_rk_form hreach hst
      rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_eq.symm.trans hv_eq)
        rw [hrk, createChain_snd_eq] at heq
        exact absurd heq.symm (ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
      · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_eq.symm.trans hv_eq)
        have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
              (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
                (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
            pqxdhLabel := rfl
        rw [hrk, hrk_eq] at heq
        exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock1_inj heq).2 (shape_lit_wr_ne_pq interp S g)
    · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have hsp : SpineRk (LoggedIkmRk (runTraceN ks ss)) true st.cks :=
          (spStateRk_of_trStoredAt (traceOkR_runTraceN hnc) hst).cks
        rw [← hu_eq, hv_eq] at hsp
        exact False.elim (rpkKg_not_spineRk_bobChain_ckOut_of_view_none interp S g hwf hnc msg' hv j_v b_v hsp)
      · obtain ⟨rk1, k, j_u, hcks, _⟩ := Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst
        have heq : (gamma' interp S g (ckOut false (chainKeyAt (createChain rk1 k st.dhs).2 j_u))).shape =
            (gamma' interp S g keys'.rk).shape := by
          have := hu_eq.symm.trans hv_eq
          rw [hcks] at this
          exact congrArg (fun t => (gamma' interp S g t).shape) this
        have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
              (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
                (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
            pqxdhLabel := rfl
        rw [createChain_snd_eq, hrk_eq] at heq
        exact absurd heq (ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
    · exact rpkKg_peel_bobQ_of_recvChainSpine interp S g hwf hnc msg' hv
        ((Symbolic.Swarm.CREF.TR.G1.stRkSpine_of_stored hreach hst).2 c hc) false hQ hu_eq
    · obtain ⟨c, hc, hu_eq⟩ :=
        (Symbolic.Swarm.CREF.TR.G1.jRkSpine_reachable hreach
          (Trace.le_refl (runTraceN ks ss))).2 k ses pk n _ rIdx src hev
      exact rpkKg_peel_bobQ_of_recvChainSpine interp S g hwf hnc msg' hv
        (Symbolic.Swarm.CREF.TR.G1.activeRecvChainSpine_imp_recvChainSpine hc) true hQ hu_eq
  · exact absurd hi (h7 b1)
  · exact ⟨hs', hi'⟩

private theorem rpkKg_peel_chainKeyAt_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) :
    ∀ j : Nat, (chainKeyAt (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
          (randTerm 10 32)).2 j).AttackerKnows (runTraceN ks ss) →
      (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
        (randTerm 10 32)).2.AttackerKnows (runTraceN ks ss)
  | 0, h => h
  | j + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at h
    have hstep := rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv h (.inl ⟨j + 1, false,
        (chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩)
      (no7_lit interp S g (ByteArray.mk #[2]))
    exact rpkKg_peel_chainKeyAt_of_view_none interp S g hwf hnc msg' hreach hv j hstep.1

private theorem rpkKg_peel_hmac_dh (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability) {rk pk sk : DY.Bytes}
    (h : (DY.KdfExtract.kdfExtract rk (DY.DiffieHellman.dh pk sk)).AttackerKnows T) :
    rk.AttackerKnows T ∧ (DY.DiffieHellman.dh pk sk).AttackerKnows T := by
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidProv_of_attackerKnows_reachable hreach h with
    ⟨hrk', hdk'⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
  · exact ⟨hrk', hdk'⟩
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm) (shape_concat_ne_dh interp S g _ _ _ _)

private theorem rpkKg_peel_hmac_pqxdhIkm (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (pk sk dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes) (h : (DY.KdfExtract.kdfExtract zeroSalt
      (pqxdhIkm (agree pk sk) dh2 dh3 dh4 ss)).AttackerKnows T) :
    (pqxdhIkm (agree pk sk) dh2 dh3 dh4 ss).AttackerKnows T := by
  unfold pqxdhIkm agree at h ⊢
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidProv_of_attackerKnows_reachable hreach h with
    ⟨_, hk'⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
  · exact hk'
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_concat interp S g _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_concat interp S g _ _ _)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).1
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_disc interp S g)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
        (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).2).1
      (shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
        (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).2).1
      (shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
        (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).2).1
      (shape_literal_ne_dh interp S g _ _ _)

private theorem rpkKg_agree_sk_ak_of_view_none {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability) {pk sk : DY.Bytes}
    (hv : (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = none)
    (h : (agree pk sk).AttackerKnows T) : sk.AttackerKnows T := by
  rcases Symbolic.Swarm.CREF.TR.G1.agree_attackerKnows_inv hreach h with hsk | ⟨s, hs, _⟩
  · exact hsk.2
  · rw [hs] at hv; dsimp only [DY.DiffieHellman.dhPk] at hv; rw [DY.BytesView.view_pack] at hv
    cases hv

private theorem rpkKg_pqxdhIkm_swap_ek_ak {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (dh1 pk sk1 sk2 : DY.Bytes) (opk : Option DY.Bytes) (ss_k ek_x : DY.Bytes)
    (hv : (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = none) (hek_x_ak : ek_x.AttackerKnows T)
    (hikm : (pqxdhIkm dh1 (agree pk sk1) (agree pk sk2) (opk.map (agree pk ·)) ss_k).AttackerKnows T) :
    (pqxdhIkm dh1 (agree ek_x sk1) (agree ek_x sk2) (opk.map (agree ek_x ·)) ss_k).AttackerKnows T := by
  obtain ⟨hdisc_ak, hk1⟩ := ak_split hikm
  obtain ⟨hdh1_ak, hk2⟩ := ak_split hk1
  obtain ⟨hdh2_ak, hk3⟩ := ak_split hk2
  obtain ⟨hdh3_ak, hR_ak⟩ := ak_split hk3
  have hsk1_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh2_ak
  have hsk2_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh3_ak
  have hek_x_key_ak := attackerKnows_x25519Key hek_x_ak
  have hdh20_ak : (agree ek_x sk1).AttackerKnows T := attacker_knows_dh _ _ _ hek_x_key_ak hsk1_ak
  have hdh30_ak : (agree ek_x sk2).AttackerKnows T := attacker_knows_dh _ _ _ hek_x_key_ak hsk2_ak
  cases opk with
  | none =>
    exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat hdh20_ak (ak_concat hdh30_ak hR_ak)))
  | some o =>
    obtain ⟨hdh4_ak, hss_ak⟩ := ak_split hR_ak
    have ho_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh4_ak
    have hdh40_ak : (agree ek_x o).AttackerKnows T := attacker_knows_dh _ _ _ hek_x_key_ak ho_ak
    exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat hdh20_ak (ak_concat hdh30_ak (ak_concat hdh40_ak hss_ak))))

private theorem rpkKg_peel_seed_to_seed0_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    {msg' : TRSignalMsg} {seed' : DY.Bytes} {c' : RecvChain}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    (hseed_ak : seed'.AttackerKnows (runTraceN ks ss))
    {ek_x : DY.Bytes} (hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss)) :
    (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
        (createChain (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk
          msg'.ratchetKey (randTerm 10 32)).2
        msg'.counter.toNat)).2.AttackerKnows (runTraceN ks ss) := by
  let T := runTraceN ks ss
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hseed_eq : seed' = DY.KdfExtract.kdfExtract (chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2
        (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat))
      (litByte 1) :=
    (consumeMessageKey_eq_spine hcmk).1
  have hseed_ak' : (DY.KdfExtract.kdfExtract (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2
        (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat))
      (litByte 1)).AttackerKnows T := hseed_eq ▸ hseed_ak
  have hckj_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hseed_ak'
    (.inl ⟨msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat, true, rfl⟩)
    (no7_lit interp S g (ByteArray.mk #[1]))).1
  have hcc_ak := rpkKg_peel_chainKeyAt_of_view_none interp S g hwf hnc msg' hreach hv
    (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat) hckj_ak
  have hrkd_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hcc_ak (.inl ⟨0, false, rfl⟩)
    (Symbolic.Swarm.CREF.TR.G1.Spine.no7_wr2 interp S g (hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac keys'.rk
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")))).1
  have hrk_d_pair := rpkKg_peel_hmac_dh interp S g hreach hrkd_ak
  have hprk_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hrk_d_pair.1
    (.inr rfl) (Symbolic.Swarm.CREF.TR.G1.Spine.no7_x1 interp S g pqxdhLabel)).1
  have hikm'_ak := rpkKg_peel_hmac_pqxdhIkm interp S g hreach (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32)
    (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
    (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct) hprk_ak
  have hikm0_ak := rpkKg_pqxdhIkm_swap_ek_ak hreach (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
    x'.ek (randTerm 5 32) (randTerm 10 32) opkTerm? (bobKemShareKg pqskTerm x'.ct)
    ek_x hv hek_x_ak hikm'_ak
  have hrk0_ak : (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock1 (ak_hmac (ak_lit _) hikm0_ak) (ak_lit _)
  have hcc0_ak : (createChain (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk
      msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
    ak_hkdfBlock2 (ak_hmac hrk0_ak hrk_d_pair.2) (ak_lit _)
  have hck0_ak := attackerKnows_chainKeyAt_srk msg'.counter.toNat hcc0_ak
  exact ak_hmac hck0_ak (ak_lit _)

private theorem rpkKg_seed_ak_exactRep {interp : ExternInterpretation} (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x') (hx' : x' ∈ preKeyRepresentationsOnKeygen
      interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hseed_ak : seed'.AttackerKnows (runTraceN ks ss)) :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain) (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b ∧
      isCanonicalKey x.ek = true ∧
      parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∧
      errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interp S g m = pt := by
  have hx'_mem := hx'
  obtain ⟨hek'_ak, _, _, _, _⟩ := hx'
  obtain ⟨hek_g, _, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'_mem
  rcases hFaith with ⟨msg₁, hparse₁, _, _, _, _, _, hpq_g, hcnt_eq, _⟩
  rw [hparse] at hparse₁; cases Option.some.inj hparse₁
  have hek_eq_drop : Symbolic.Swarm.CREF.TR.ekBytes q = (q.baseKey.take 33).drop 1 := by
    unfold Symbolic.Swarm.CREF.TR.ekBytes
    change (q.baseKey.drop 1).take (33 - 1) = (q.baseKey.take 33).drop 1
    exact List.drop_take.symm
  have hek_canon : DY.X25519.leValue ((gamma interp S g x'.ek).map BitVec.toNat) < DY.X25519.p25519 := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.1
  have hek_notlow : DY.X25519.isLowOrderKey ((gamma interp S g x'.ek).map BitVec.toNat) = false ∧
      X25519TorsionFree (gamma interp S g x'.ek) := by
    rw [hek_g, hek_eq_drop]; exact ⟨hc.baseKey_ok.2.2.1, hc.baseKey_ok.2.2.2⟩
  cases hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF with
  | some s =>
    have hek_key : DY.X25519.normalizeX25519Key x'.ek = DY.DiffieHellman.dhPk s.sk := by
      have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key x'.ek)
      rw [hv] at hpv; exact hpv.symm
    let ek_x := DY.X25519.normalizeX25519Key x'.ek
    have hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss) := attackerKnows_x25519Key hek'_ak
    have hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek :=
      Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
        hcontracts.2.2 x'.ek s.sk hek_key hek_canon hek_notlow.2
    have hdhPk_var : (DY.DiffieHellman.dhPk s.sk).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none _ _
    have hdhPk_norm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk s.sk) = DY.DiffieHellman.dhPk s.sk := by
      unfold DY.X25519.normalizeX25519Key; rw [hdhPk_var]
    have hek_x_can : isCanonicalKey ek_x = true := by
      dsimp only [ek_x]; rw [hek_key]
      unfold isCanonicalKey DY.Libsignal.PQXDH.x25519LowOrder
      rw [hdhPk_var, hdhPk_norm]
      dsimp only [DY.Literal.bytesToLiteral, DY.DiffieHellman.dhPk]
      rw [DY.BytesView.view?_pack_eq_none _ _]; rfl
    have hkeys_eq : bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩ =
        bobHandshakeKeysKg pqskTerm opkTerm? x' := by
      have hkey_idem : DY.X25519.normalizeX25519Key ek_x = DY.X25519.normalizeX25519Key x'.ek := by
        dsimp only [ek_x]; rw [hek_key, hdhPk_norm]
      have hagr : ∀ sk, agree ek_x sk = agree x'.ek sk := fun sk => by
        unfold agree; rw [hkey_idem]
      unfold bobHandshakeKeysKg
      simp only [hagr]
    exact rpkKg_forged_exactRep_of_ek hcontracts hwf hsetup hc hnk hx'_mem hparse hcmk hspqr hlow'
      hek_x_ak hek_x_gam hek_x_can (hkeys_eq ▸ hcmk) (hkeys_eq ▸ hspqr) hseed_ak
  | none =>
    let ek_x := litOf (gamma interp S g x'.ek)
    have hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss) := knows_litOf _ _
    have hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek := gamma_litOf interp S g _
    have hek_x_can : isCanonicalKey ek_x = true := Symbolic.Swarm.CREF.leaf_isCanonicalKey_litOf _ hek_notlow.1
    have hseed0_ak := rpkKg_peel_seed_to_seed0_of_view_none interp S g hwf hnc hreach hcmk hv hseed_ak hek_x_ak
    let x0 : PreKeyRepKg := ⟨ek_x, x'.ct, x'.msg⟩
    let keys0 := bobHandshakeKeysKg pqskTerm opkTerm? x0
    have hctr'_le : msg'.counter.toNat ≤ maxForwardJumps := by
      rw [hcnt_eq]; exact hc.ctr_le
    obtain ⟨c0, hcmk0⟩ := Symbolic.Swarm.CREF.TR.consumeMessageKey_index_zero msg'.ratchetKey
      (createChain keys0.rk msg'.ratchetKey (randTerm 10 32)).2 msg'.counter hctr'_le 2
    obtain ⟨st0, salt0, hspqr0, _⟩ := Symbolic.Swarm.CREF.TR.spqrRecv_init_b2a_of_gamma_ne_nil
      interp S g keys0.pqr msg'.pqRatchet (preKeySpqrIndex q) (hpq_g ▸ hc.pqRatchet_ne)
    exact rpkKg_forged_exactRep_of_ek hcontracts hwf hsetup hc hnk hx'_mem hparse hcmk hspqr hlow'
      hek_x_ak hek_x_gam hek_x_can hcmk0 hspqr0 hseed0_ak

/-! ### 5B.2 Case B Split (`bsKg_g1a_case_split`) -/

private theorem exists_honestSalt_of_not_macTagForgery_kg
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {salts : List DY.Bytes} {p : PreKeyFields} {x : PreKeyRepKg}
    {msg₀ : TRSignalMsg} {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    {c' : RecvChain} {st' salt' seed' : DY.Bytes} (hopk : bobOpkKg? ks p = some opkTerm?)
    (hpq : bobPqskKg? ks p = some pqskTerm) (hguard : bobTrialGuardKg ks tr p x msg₀ opkTerm? = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hNotKnows : ¬ seed'.AttackerKnows tr) (hMacBytes : gamma interp S g (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire) =
      gamma interp S g msg₀.mac)
    (hNotOwn : ¬ MacTagForgeryOrCollisionKg
      interp S g (fun u => u.AttackerKnows tr) salts msg₀ (bobTrialsKeygen ks tr p x msg₀)) :
    ∃ salt₁ ∈ salts, gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
        gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
      gamma interp S g (trMsgKeys salt₁ seed').macKey = gamma interp S g (trMsgKeys salt' seed').macKey ∧
      gamma interp S g (trMsgKeys salt₁ seed').iv = gamma interp S g (trMsgKeys salt' seed').iv := by
  have hbt := bobTrialsKeygen_some_some hopk hpq hguard hcmk
  have hmem_ctx :
      ({ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))
         myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))
         extra := [(bobHandshakeKeysKg pqskTerm opkTerm? x).rk, (bobHandshakeKeysKg pqskTerm opkTerm? x).ck,
                   (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr,
                   (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀).chainKey,
                   c'.chainKey] ++
           skippedSeeds (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀) msg₀.counter
         ownSalts := [salt']
         seed? := some seed' } : TrialCtxKg) ∈ bobTrialsKeygen ks tr p x msg₀ := by
    rw [hbt, hspqr]
    simp
  by_contra hno
  push Not at hno
  apply hNotOwn
  left
  refine ⟨_, hmem_ctx, seed', rfl, salt', by simp, hMacBytes, hNotKnows, fun salt hsalt htri => ?_⟩
  have h1 := congrArg Prod.fst htri
  have h2 := congrArg (fun p => p.2.1) htri
  have h3 := congrArg (fun p => p.2.2) htri
  exact hno salt hsalt h1 h2 h3

private theorem bsKg_g1_noSelfMemo_len8_of_notSpqrHeaded
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (p : PreKeyFields) (x : PreKeyRepKg) (msg₀ : TRSignalMsg)
    (pqskTerm : DY.Bytes) (opkTerm? : Option DY.Bytes) (salt₁ seed₁ : DY.Bytes) (c' : RecvChain)
    (hopk : bobOpkKg? ks p = some opkTerm?) (hpq : bobPqskKg? ks p = some pqskTerm)
    (hguard : bobTrialGuardKg ks (runTraceN ks ss) p x msg₀ opkTerm? = true)
    (hparse₀ : parseTrSignalMsg x.msg = some msg₀)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed₁, c'))
    (hsalt₁ : salt₁ ∈ honestSaltsOfKeygen ks ss) (hmac_ne_nil : gamma interp S g msg₀.mac ≠ [])
    (hns : notSpqrHeaded msg₀.mac) (hpt : msg₀.mac ∉ plaintextTermsKg vis)
    (hpt_vis : ∀ v ∈ vis, v.kind = .pt → ∃ idx, v.terms = [randTerm idx 32])
    (hNotMemo : ¬ MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows (runTraceN ks ss)) (runTraceN ks ss) vis
      ([x.ek, x.ct, x.msg] ++ (bobTrialsKeygen ks (runTraceN ks ss) p x msg₀).flatMap
          (trialTermsKg (honestSaltsOfKeygen ks ss) msg₀))
      [])
    (hMacEq : gamma interp S g msg₀.mac = gamma interp S g (computeMac (trMsgKeys salt₁ seed₁).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)) :
    (gamma' interp S g msg₀.mac).shape = (gamma' interp S g (computeMac (trMsgKeys salt₁ seed₁).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)).shape := by
  let cmac := computeMac (trMsgKeys salt₁ seed₁).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire
  have hno := Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀
  have hself_mac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g msg₀.mac hmac_ne_nil hns hno
  have hmac_in_msg : (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
        (gamma' interp S g x.msg).memo := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse₀]
    exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _ hself_mac
  have hself_cmac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g cmac
    (hMacEq ▸ hmac_ne_nil) (Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded_computeMac _ _ _ _)
    (Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_computeMac _ _ _ _)
  have hcmac_mem : cmac ∈ (bobTrialsKeygen ks (runTraceN ks ss) p x msg₀).flatMap
      (trialTermsKg (honestSaltsOfKeygen ks ss) msg₀) :=
    computeMac_mem_bobTrialTermsKg hopk hpq hguard hcmk hsalt₁
  have hcmac_not_pt : cmac ∉ plaintextTermsKg vis := trunc8_not_mem_plaintextTermsKg vis hpt_vis _
  have hinj : DY.Libsignal.Composed.Refinement.Keygen.assumedInjectiveKg cmac = true := by
    have hv : (cmac.view? DY.Trunc.Trunc8.SubF).isSome = true := by
      dsimp only [cmac, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8]
      rw [DY.BytesView.view_pack]; rfl
    unfold DY.Libsignal.Composed.Refinement.Keygen.assumedInjectiveKg
    rw [hv]; simp
  by_contra hne_sh
  apply hNotMemo
  refine ⟨(msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac),
    ?_, (cmac, (gamma' interp S g cmac).shape, gamma interp S g cmac),
    ?_, hne_sh, Or.inr hinj, ?_, ?_, hMacEq⟩
  · rw [List.mem_flatMap]; exact ⟨x.msg, by simp, hmac_in_msg⟩
  · rw [List.mem_append]; right; rw [List.mem_flatMap]
    exact ⟨cmac, List.mem_append_right _ hcmac_mem, hself_cmac⟩
  · intro hm; simp [List.append_nil] at hm; exact False.elim (hpt hm)
  · intro hm; simp [List.append_nil] at hm; exact False.elim (hcmac_not_pt hm)

private def BsG1bHonestSendCaseKg
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (msg₀ : TRSignalMsg) (seed' salt' : DY.Bytes) : Prop :=
  ∃ (salt₁ : DY.Bytes), salt₁ ∈ honestSaltsOfKeygen ks ss ∧ (gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
      gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').macKey = gamma interp S g (trMsgKeys salt' seed').macKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').iv = gamma interp S g (trMsgKeys salt' seed').iv) ∧
    ∃ (pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : DY.Bytes) (ns_s pn_s : UInt32) (t_s : Nat) (st_s : TRState),
      let wire_s := DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a_s) ns_s pn_s
        (DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
      let inp₀ := DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt_s seed_s).macKey
        (DY.Concat.concat myIk_s (DY.Concat.concat peerIk_s wire_s))
      msg₀.mac = DY.Trunc.trunc8 inp₀ ∧
      (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss) ∧
      pqSalt_s.AttackerKnows (runTraceN ks ss) ∧
      (DY.Concat.concat wire_s (DY.Trunc.trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a_s = randTerm t_s 32 ∧
      st_s ∈ availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk_s ∧
      st_s.peerIk = peerIk_s ∧
      (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed_s ∧
      (gamma' interp S g inp₀).shape = (gamma' interp S g
          (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed').macKey
            (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
              (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)))).shape

private def BsG1cOwnKeyCaseKg
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (msg₀ : TRSignalMsg) (seed' salt' : DY.Bytes) : Prop :=
  ∃ (salt₁ inp₀ : DY.Bytes), salt₁ ∈ honestSaltsOfKeygen ks ss ∧ (gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
      gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').macKey = gamma interp S g (trMsgKeys salt' seed').macKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').iv = gamma interp S g (trMsgKeys salt' seed').iv) ∧
    msg₀.mac = DY.Trunc.trunc8 inp₀ ∧
    inp₀.AttackerKnows (runTraceN ks ss) ∧
    (gamma' interp S g inp₀).shape = (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed').macKey
          (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
            (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)))).shape

private theorem bsKg_g1a_case_split
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (p : PreKeyFields) (x' : PreKeyRepKg) (msg₀ : TRSignalMsg)
    (pqskTerm : DY.Bytes) (opkTerm? : Option DY.Bytes) (st' salt' seed' : DY.Bytes) (c' : RecvChain)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx'_msg_ak : x'.msg.AttackerKnows (runTraceN ks ss)) (hopk : bobOpkKg? ks p = some opkTerm?)
    (hpq : bobPqskKg? ks p = some pqskTerm) (hguard : bobTrialGuardKg ks (runTraceN ks ss) p x' msg₀ opkTerm? = true)
    (hparse₀ : parseTrSignalMsg x'.msg = some msg₀)
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg₀)
      msg₀.counter = some (seed', c'))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hmac_ne_nil : gamma interp S g msg₀.mac ≠ []) (hns_mac : notSpqrHeaded msg₀.mac)
    (hpt_mac : msg₀.mac ∉ plaintextTermsKg vis)
    (hpt_vis : ∀ v ∈ vis, v.kind = .pt → ∃ idx, v.terms = [randTerm idx 32])
    (hNotMemo : ¬ MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows (runTraceN ks ss)) (runTraceN ks ss) vis
      ([x'.ek, x'.ct, x'.msg] ++ (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀).flatMap
          (trialTermsKg (honestSaltsOfKeygen ks ss) msg₀))
      [])
    (hNotOwn : ¬ MacTagForgeryOrCollisionKg interp S g (fun u => u.AttackerKnows (runTraceN ks ss))
      (honestSaltsOfKeygen ks ss) msg₀
      (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀))
    (hMacBytes : gamma interp S g (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire) =
      gamma interp S g msg₀.mac) :
    seed'.AttackerKnows (runTraceN ks ss) ∨
    BsG1bHonestSendCaseKg interp ks S g ss msg₀ seed' salt' ∨
    BsG1cOwnKeyCaseKg interp ks S g ss msg₀ seed' salt' := by
  by_cases hSeedKnows : seed'.AttackerKnows (runTraceN ks ss)
  · exact Or.inl hSeedKnows
  · obtain ⟨salt₁, hsalt₁, hck₁_eq, hmk₁_eq, hiv₁_eq⟩ :=
      exists_honestSalt_of_not_macTagForgery_kg hopk hpq hguard hcmk' hspqr' hSeedKnows hMacBytes hNotOwn
    have hcmac_eq := Symbolic.Swarm.CREF.TR.G1.gamma_computeMac_congr_macKey interp S g
      (trMsgKeys salt₁ seed').macKey (trMsgKeys salt' seed').macKey
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire hmk₁_eq
    have hMacEq := hMacBytes.symm.trans hcmac_eq.symm
    have hShMac := bsKg_g1_noSelfMemo_len8_of_notSpqrHeaded interp ks S g ss vis p x' msg₀
      pqskTerm opkTerm? salt₁ seed' c' hopk hpq hguard hparse₀ hcmk' hsalt₁ hmac_ne_nil
      hns_mac hpt_mac hpt_vis hNotMemo hMacEq
    let rhsHmac := DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed').macKey
      (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire))
    have hview : DY.Bytes.view? (gamma' interp S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
        some { input := (gamma' interp S g rhsHmac).shape } := by
      rw [hShMac]; unfold computeMac; rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_trunc8_tr]
      exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _
    obtain ⟨inp₀, hmac_eq, hshape_eq⟩ :=
      (Symbolic.Swarm.CREF.TR.RecvDecStep.view?_trunc8_shape_eq_some_iff interp S g msg₀.mac
        (gamma' interp S g rhsHmac).shape).mp hview
    have hmac₀_knows := Symbolic.Swarm.CREF.TR.G1.attackerKnows_mac_of_parseTrSignalMsg hx'_msg_ak hparse₀
    have hmac_knows : (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss) := hmac_eq ▸ hmac₀_knows
    rcases macKdfSafe_kg_trunc8_inv_strong ks ss inp₀ hreach hmac_knows with
      hinp_knows | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, t_s, st_s,
        hinp_eq, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s⟩
    · exact Or.inr (Or.inr ⟨salt₁, inp₀, hsalt₁, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩, hmac_eq, hinp_knows, hshape_eq⟩)
    · subst hinp_eq
      exact Or.inr (Or.inl ⟨salt₁, hsalt₁, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩,
        pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s, ns_s, pn_s, t_s, st_s,
        hmac_eq, hmac_knows, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s,
        hshape_eq⟩)

/-! ### 5B.3 Subcase B1: Honest-Send MAC Branch (`rpkKg_bsG1bHonestSendCase`) -/

private theorem rpkKg_g1b_ek_honest (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    {msg' : TRSignalMsg} {seed' : DY.Bytes} {c' : RecvChain} {st_s : TRState}
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hst_s : st_s ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hseed : (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed') :
    ∃ t, DY.X25519.normalizeX25519Key x'.ek = DY.DiffieHellman.dhPk (randTerm t 32) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  obtain ⟨hseed_eq, _⟩ := consumeMessageKey_eq_spine hcmk
  have hck_eq : st_s.cks = chainKeyAt (bobInitChainKg keys' msg').chainKey
      (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat) :=
    (kdfExtract_injective (hseed.trans hseed_eq)).1
  have hsp : SpineRk (LoggedIkmRk (runTraceN ks ss)) true st_s.cks := (spStateRk_runTraceN hnc hst_s).cks
  rw [hck_eq] at hsp
  have hsp1 := spineRk_of_chainKeyAt interp S g _ hsp
  have hsp2 : SpineRk (LoggedIkmRk (runTraceN ks ss)) true (DY.Libsignal.TripleRatchet.kdfRk keys'.rk
        (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32))).2 :=
    hsp1
  obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g hsp2
  have hlog : LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_pqxdhKdf_rk_inv interp S g hrk
  obtain ⟨a, b, e, d, ss_k, hm, hroles, _⟩ := loggedIkmRk_roleHoles hlog
  have hb : agree x'.ek (randTerm 5 32) = b := by
    unfold pqxdhIkm at hm
    exact (concat_injective (concat_injective (concat_injective hm).2).2).1
  obtain ⟨_, ⟨pk', t, hbdh, hek⟩, _, _⟩ := hroles
  have hikAt := ikAt_bob_runTraceN hwf hnc
  have hdh : DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x'.ek) (randTerm 5 32) =
      DY.DiffieHellman.dh pk' (randTerm t 32) := by
    rw [← hbdh, ← hb]; rfl
  have hne_t : 5 ≠ t := fun h =>
    ekAt_ikAt_false _ t hek (h ▸ hikAt)
  exact ⟨t, Symbolic.Swarm.CREF.G1bAux.dh_eq_dh_of_ne hne_t hdh⟩

private theorem rpkKg_bsG1bHonestSendCase {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t → (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hdec_wire : interp aesCbcDecryptSymbol [gamma interp S g msg'.ciphertext,
       gamma interp S g (trMsgKeys salt' seed').cipherKey,
       (gamma interp S g (trMsgKeys salt' seed').iv).take 16] = some pt)
    (hCase : BsG1bHonestSendCaseKg interp ks S g ss msg' seed' salt') :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain) (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b ∧
      isCanonicalKey x.ek = true ∧
      parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∧
      errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interp S g m = pt := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32) := by
    rcases hc.opk_cases with ⟨_, h0, _⟩ | ⟨oidx, hoidx, _, h1, _, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨oidx, hoidx, h1⟩
  obtain ⟨salt₁, _, ⟨hck_eq, _, hiv_eq⟩, pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s,
    pqMsg_s, ns_s, pn_s, t_s, st_s, hmac_eq, _, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s,
    hpeerIk_s, hseed_s, hsh_inp⟩ := hCase
  obtain ⟨hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
    Symbolic.Swarm.CREF.TR.G1.shape_inp_honest_inj interp S g hsh_inp
  have hx'_mem := hx'
  obtain ⟨hek_ak, hct_ak, _, hmatch, p₀, hp₀, hfaith⟩ := hx'
  obtain ⟨hek_g, _, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'_mem
  rcases hFaith with ⟨msg₁_f, hparse₁_f, _, _, _, _, _, hpq_g, _, _⟩
  rw [hparse] at hparse₁_f; cases Option.some.inj hparse₁_f
  have hek_eq_drop : Symbolic.Swarm.CREF.TR.ekBytes q = (q.baseKey.take 33).drop 1 := by
    unfold Symbolic.Swarm.CREF.TR.ekBytes
    change (q.baseKey.drop 1).take (33 - 1) = (q.baseKey.take 33).drop 1
    exact List.drop_take.symm
  have hek_canon : DY.X25519.leValue ((gamma interp S g x'.ek).map BitVec.toNat) < DY.X25519.p25519 := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.1
  have hek_tf : X25519TorsionFree (gamma interp S g x'.ek) := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.2.2
  have hseed_eq : seed_s = seed' := by
    have hu := spineRk_bobSeedKg (T := runTraceN ks ss) hcmk
    have hv : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true seed_s := by
      rw [← hseed_s]
      exact spineRk_mono (fun _ _ h => Or.inl h) (.ckStep2 (spStateRk_runTraceN hnc hst_s).cks)
    exact oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak halice_len32 hv hu hseed_sh rfl
  have hIk := availableIkShapeId_runTraceN hnc hst_s
  have hmyIk_eq : myIk_s = serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) := by
    rw [← hmyIk_s] at hmyIk_sh ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_of_shape_eq_of_shapeId hIk.1 (Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk
        (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 0))) hmyIk_sh
  have hpeerIk_eq : peerIk_s = serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) := by
    rw [← hpeerIk_s] at hpeerIk_sh ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_of_shape_eq_of_shapeId hIk.2 (Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk
        (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 5))) hpeerIk_sh
  obtain ⟨t_e, hek_key⟩ := rpkKg_g1b_ek_honest interp S g hwf hnc hcmk hst_s (hseed_s.trans hseed_eq)
  have hek_gamma : gamma interp S g (DY.X25519.normalizeX25519Key x'.ek) = gamma interp S g x'.ek :=
    Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
      hcontracts.2.2 x'.ek (randTerm t_e 32) hek_key hek_canon hek_tf
  let ct_s := DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s
  let wire_s := DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a_s) ns_s pn_s ct_s pqMsg_s
  let t' := DY.Concat.concat wire_s msg'.mac
  let msg₁ : TRSignalMsg :=
    { wire := wire_s, mac := msg'.mac, version := messageVersion,
      ratchetKey := DY.DiffieHellman.dhPk a_s, counter := ns_s,
      ciphertext := ct_s, pqRatchet := pqMsg_s }
  have hmac' : msg'.mac = computeMac (trMsgKeys pqSalt_s seed_s).macKey myIk_s peerIk_s wire_s := by
    unfold computeMac; exact hmac_eq
  obtain ⟨hver_eq, hsh_rk, hctr_eq, hsh_ct, hsh_pq⟩ : messageVersion = msg'.version ∧
      (gamma' interp S g (DY.DiffieHellman.dhPk a_s)).shape = (gamma' interp S g msg'.ratchetKey).shape ∧
      ns_s = msg'.counter ∧
      (gamma' interp S g ct_s).shape = (gamma' interp S g msg'.ciphertext).shape ∧
      (gamma' interp S g pqMsg_s).shape = (gamma' interp S g msg'.pqRatchet).shape := by
    unfold parseTrSignalMsg at hparse
    cases hsp : DY.Concat.split x'.msg (x'.msg.length - DY.Trunc.trunc8Length) with
    | none => rw [hsp] at hparse; cases hparse
    | some wm =>
      rcases wm with ⟨w₀, mac₀⟩
      rw [hsp] at hparse; dsimp only [Bind.bind, Option.bind] at hparse
      have hvp := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF w₀
      cases hwf_w : DY.TrWire.trWireMsgFields? w₀ with
      | none => rw [hwf_w] at hparse; cases hparse
      | some x₀ =>
        rw [hwf_w] at hparse; dsimp only [Pure.pure] at hparse
        have hview : w₀.view? DY.TrWire.TrWireMsg.SubF = some x₀ := hwf_w
        rw [hview] at hvp; dsimp only at hvp
        injection hparse with hmsg; subst hmsg
        rw [← hvp] at hwire_sh
        obtain ⟨_, hv_eq, hsh_rk, hctr_eq, _, hsh_ct, hsh_pq, _⟩ :=
          Symbolic.Swarm.CREF.TR.G1.trWireMsg_shape_eq_imp_addr_eq interp interp S S g g
            messageVersion (DY.DiffieHellman.dhPk a_s) ns_s pn_s ct_s pqMsg_s
            DY.TrWire.canonicalVariation x₀.version x₀.senderRatchetKey x₀.counter
            x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation hwire_sh
        exact ⟨by dsimp only; rw [← hv_eq]; decide, hsh_rk, hctr_eq, hsh_ct, hsh_pq⟩
  have hrk_eq : DY.DiffieHellman.dhPk a_s = msg'.ratchetKey := by
    rw [ha_eq] at hsh_rk ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t_s hsh_rk
  have hct_gamma := gamma_eq_of_shape_eq interp S g ct_s msg'.ciphertext hsh_ct
  have hpq_gamma := gamma_eq_of_shape_eq interp S g pqMsg_s msg'.pqRatchet hsh_pq
  have hwire_gamma := gamma_eq_of_shape_eq interp S g wire_s msg'.wire hwire_sh
  have hparse₁ : parseTrSignalMsg t' = some msg₁ := by
    dsimp only [t', msg₁]; rw [hmac']
    exact Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac
      (DY.DiffieHellman.dhPk a_s) ns_s pn_s ct_s pqMsg_s
      (trMsgKeys pqSalt_s seed_s).macKey myIk_s peerIk_s
  have ht'_gamma : gamma interp S g t' = gamma interp S g x'.msg := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse]
    dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat, hwire_gamma]
  have hv_var : (DY.DiffieHellman.dhPk (randTerm t_e 32)).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none _ _
  have hv_lit : (DY.DiffieHellman.dhPk (randTerm t_e 32)).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none _ _
  have hkk : DY.X25519.normalizeX25519Key (DY.X25519.normalizeX25519Key x'.ek) =
      DY.X25519.normalizeX25519Key x'.ek := by
    rw [hek_key]; simp only [DY.X25519.normalizeX25519Key, hv_var]
  have hkeys₁ : bobHandshakeKeysKg pqskTerm opkTerm? ⟨DY.X25519.normalizeX25519Key x'.ek, x'.ct, t'⟩ = keys' := by
    unfold keys' bobHandshakeKeysKg agree; simp only [hkk]
  have hchain : bobInitChainKg keys' msg₁ = bobInitChainKg keys' msg' := by
    unfold bobInitChainKg; dsimp only [msg₁]; rw [hrk_eq]
  have hcmk₁ : consumeMessageKey (bobInitChainKg keys' msg₁) msg₁.counter = some (seed', c') := by
    rw [hchain]; dsimp only [msg₁]; rw [hctr_eq]; exact hcmk
  have hpq_ne_s : DY.Spqr.spqrEmptyMsg msg₁.pqRatchet = false :=
    Symbolic.Swarm.CREF.TR.spqrEmptyMsg_false_of_gamma_ne_nil interp S g _
      (by dsimp only [msg₁]; rw [hpq_gamma, hpq_g]; exact hc.pqRatchet_ne)
  obtain ⟨st₁, hspqr₁⟩ : ∃ st₁, DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr spqrB2A)
      msg₁.pqRatchet (preKeySpqrIndex q) = some (st₁, salt') := by
    have hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr spqrB2A)
        msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt') := hspqr
    unfold DY.Spqr.spqrRecv at hspqr' ⊢
    rw [hpq_ne_s]
    split at hspqr'
    · cases hspqr'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hvw : (DY.Spqr.spqrInit keys'.pqr spqrB2A).view? DY.Spqr.InitState.SubF = some ⟨keys'.pqr, spqrB2A⟩ := by
        unfold DY.Spqr.spqrInit; exact DY.BytesView.view_pack _
      rw [hvw] at hspqr' ⊢
      dsimp only at hspqr' ⊢
      cases hd : DY.Spqr.spqrParamsDir? spqrB2A with
      | none => rw [hd] at hspqr'; cases hspqr'
      | some dir =>
        rw [hd] at hspqr'
        simp only [Option.some.injEq, Prod.mk.injEq] at hspqr'
        exact ⟨_, by rw [← hspqr'.2]⟩
  refine ⟨⟨DY.X25519.normalizeX25519Key x'.ek, x'.ct, t'⟩, msg₁, c', st₁, salt', seed', pqSalt_s, m_s, rfl,
    ⟨attackerKnows_x25519Key hek_ak, hct_ak, ?_, ?_, p₀, hp₀, ?_⟩,
    ?_, hparse₁, ?_, hkeys₁.symm ▸ hcmk₁, hkeys₁.symm ▸ hspqr₁, hpq_ak, ?_, ?_, ?_⟩
  · dsimp only [t']; rw [hmac_eq]; exact ht'_ak
  · obtain ⟨p₁, hp₁, hbase, hkyb, hmsgb⟩ := hmatch
    exact ⟨p₁, hp₁, by rw [hek_gamma]; exact hbase, hkyb, by rw [ht'_gamma]; exact hmsgb⟩
  · obtain ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩ := hfaith
    rw [hparse] at hparse₀; cases hparse₀
    refine ⟨msg₁, hparse₁, hwire_gamma.trans hw₀, hm₀, hspqr₀, hct_gamma.trans hct₀,
      by dsimp only [msg₁]; rw [hrk_eq]; exact hrk₀, hpq_gamma.trans hpq₀,
      by dsimp only [msg₁]; rw [hctr_eq]; exact hcnt₀,
      by dsimp only [msg₁]; rw [hver_eq]; exact hv₀'⟩
  · show isCanonicalKey (DY.X25519.normalizeX25519Key x'.ek) = true
    rw [hek_key]
    simp only [isCanonicalKey, DY.Libsignal.PQXDH.x25519LowOrder,
      DY.X25519.normalizeX25519Key, hv_var, DY.Literal.bytesToLiteral,
      DY.Literal.CanMkLiteral.bytesToLiteral, hv_lit]; rfl
  · dsimp only [msg₁]; rw [hrk_eq]; exact hlow'
  · dsimp only [msg₁]; rw [hmac', ← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]
  · dsimp only [msg₁, ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _
  · have hpqs_gamma := gamma_eq_of_shape_eq interp S g pqSalt_s salt₁ hpq_sh
    have hseed_gamma : gamma interp S g seed_s = gamma interp S g seed' := by rw [hseed_eq]
    rw [← hck_eq, ← hiv_eq] at hdec_wire
    exact Symbolic.Swarm.CREF.TR.G1.gamma_m_eq_ptext_of_decOk interp hcontracts.1 S g
      hpqs_gamma hseed_gamma hct_gamma hdec_wire

/-! ### 5B.4 Subcase B2: Own-Key MAC Branch Exclusion (`rpkKg_not_bsG1cOwnKeyCase`) -/

private def BobQKg (keys' : HandshakeKeys) (msg' : TRSignalMsg) (v : DY.Bytes) : Prop :=
  (∃ (j : Nat) (b : Bool), v = ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)) ∨
  v = keys'.rk

private def SeedSepAKBobKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (T : ExecTrace) (Q : DY.Bytes → Prop) : Prop :=
  ∀ (u' v' : DY.Bytes), u'.AttackerKnows T →
    (Symbolic.Swarm.CREF.TR.G1.HonestKdfOut T u' ∨ Symbolic.Swarm.CREF.TR.G1.Spine.SkippedSeedLogged T u') →
    Q v' → (gamma' interp S g u').shape = (gamma' interp S g v').shape →
    u' = v' ∨ v'.AttackerKnows T ∨ ∃ (s i₀ : DY.Bytes), u' = DY.KdfExtract.kdfExtract s i₀ ∧
        s.AttackerKnows T ∧ i₀.AttackerKnows T

private theorem seedSepAK_bobQKg_of_recvChainSpine
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} (msg' : TRSignalMsg) (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss)) (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {c : RecvChain} (hc : Symbolic.Swarm.CREF.TR.G1.RecvChainSpine (runTraceN ks ss) c) (b_u : Bool) {v' : DY.Bytes}
    (hv : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' v')
    (hsh : (gamma' interp S g (ckOut b_u c.chainKey)).shape = (gamma' interp S g v').shape) :
    ckOut b_u c.chainKey = v' ∨ v'.AttackerKnows (runTraceN ks ss) ∨ ∃ (s i₀ : DY.Bytes),
        ckOut b_u c.chainKey = DY.KdfExtract.kdfExtract s i₀ ∧
        s.AttackerKnows (runTraceN ks ss) ∧ i₀.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  rcases hc with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ |
      ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j_u, hcj, _⟩
  · have hroot_sp : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true
        (ckOut b_u c.chainKey) := by
      rw [hcj]
      obtain ⟨p', st', i', j', hst', hcks, _⟩ := hH
      have hsp0 : SpineRk (LoggedIkmRk (runTraceN ks ss)) true (createChain rk' c.ratchetKey (randTerm t 32)).2 :=
        spineRk_of_chainKeyAt interp S g j' (hcks ▸ (spStateRk_of_trStoredAt (traceOkR_runTraceN hnc) hst').cks)
      exact spineRk_ckOut b_u (spineRk_chainKeyAt (spineRk_mono (fun _ _ h => Or.inl h) hsp0) j_u)
    rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · have hv_sp := spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
        (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') j_v b_v
      exact .inl (oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak
        halice_len32 hroot_sp hv_sp hsh rfl)
    · rw [hcj, createChain_snd_eq] at hsh
      have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [hrk_eq] at hsh
      exact absurd hsh (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj, createChain_snd_eq]
    exact .inr (.inr (Symbolic.Swarm.CREF.CliPure.ckOut_hkdfBlock2_split_of_ak hprk b_u j_u))
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hcj, pqxdhKdf_ck_eq, createChain_snd_eq] at hsh
      have hroot := (Symbolic.Swarm.CREF.CliPure.ckOut_align hsh).2.2
      have hlbl := (Symbolic.Swarm.CREF.CliPure.hkdfBlock2_inj hroot).2
      exact absurd hlbl.symm (shape_lit_wr_ne_pq interp S g)
    · rw [hcj, pqxdhKdf_ck_eq] at hsh
      have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [hrk_eq] at hsh
      exact absurd hsh (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

private theorem seedSepAK_bobQKg (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (pqskTerm : DY.Bytes) {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} (msg' : TRSignalMsg) (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss)) (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32) :
    SeedSepAKBobKg interp S g (runTraceN ks ss) (BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg') := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  intro u' v' _ hu hv hsh
  rcases hu with ⟨me, st, idx, hst, rfl | rfl | ⟨c, hc, rfl⟩⟩ | ⟨k, ses, pk, n, rIdx, src, hev⟩
  · obtain ⟨prk, hrk⟩ := Symbolic.Swarm.CREF.CliPure.stored_rk_form hreach hst
    rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hrk, createChain_snd_eq] at hsh
      exact absurd hsh.symm (ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
    · have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [hrk, hrk_eq] at hsh
      exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock1_inj hsh).2 (shape_lit_wr_ne_pq interp S g)
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · have hu_sp : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true st.cks :=
        spineRk_mono (fun _ _ h => Or.inl h) (spStateRk_of_trStoredAt (traceOkR_runTraceN hnc) hst).cks
      have hv_sp := spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
        (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') j_v b_v
      exact .inl (oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak
        halice_len32 hu_sp hv_sp hsh rfl)
    · obtain ⟨rk1, k, j_u, hcks, _⟩ := Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst
      have hsh' : (gamma' interp S g (ckOut false (chainKeyAt (createChain rk1 k st.dhs).2 j_u))).shape =
          (gamma' interp S g keys'.rk).shape := by
        simpa [ckOut, ← hcks] using hsh
      have hrk_eq : keys'.rk = hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          pqxdhLabel := rfl
      rw [createChain_snd_eq, hrk_eq] at hsh'
      exact absurd hsh' (ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
  · exact seedSepAK_bobQKg_of_recvChainSpine interp hwf S g hnc hopk_valid msg' hreach hct_ak
      halice_len32 ((Symbolic.Swarm.CREF.TR.G1.stRkSpine_of_stored hreach hst).2 c hc) false hv hsh
  · obtain ⟨c, hc, rfl⟩ :=
      (Symbolic.Swarm.CREF.TR.G1.jRkSpine_reachable hreach
        (Trace.le_refl (runTraceN ks ss))).2 k ses pk n u' rIdx src hev
    exact seedSepAK_bobQKg_of_recvChainSpine interp hwf S g hnc hopk_valid msg' hreach hct_ak
      halice_len32 (Symbolic.Swarm.CREF.TR.G1.activeRecvChainSpine_imp_recvChainSpine hc) true hv hsh

private theorem peel_stepAK_bobKg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T : ExecTrace} (hT : T.Reachable DY.Libsignal.Composed.reachability)
    {Q : DY.Bytes → Prop} (hSP : SeedSepAKBobKg interp S g T Q)
    {s₁ i₁ u : DY.Bytes} (hQv : Q (DY.KdfExtract.kdfExtract s₁ i₁))
    (h7 : ∀ b1, (gamma' interp S g (DY.Concat.concat b1 (DY.Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape)
    (hu : u.AttackerKnows T) (hsh : (gamma' interp S g u).shape =
      (gamma' interp S g (DY.KdfExtract.kdfExtract s₁ i₁)).shape) :
    (DY.KdfExtract.kdfExtract s₁ i₁).AttackerKnows T ∨ ∃ s' i', u = DY.KdfExtract.kdfExtract s' i' ∧
        (gamma' interp S g s').shape = (gamma' interp S g s₁).shape ∧
        (gamma' interp S g i').shape = (gamma' interp S g i₁).shape ∧
        s'.AttackerKnows T ∧ i'.AttackerKnows T := by
  obtain ⟨s', i', hu_eq, hs, hi, hprov⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.peel_outer interp S g hT hu hsh
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases hSP u _ hu hH hQv hsh with h | h | ⟨s'', i'', hu'', hs'', hi''⟩
    · exact .inl (h ▸ hu)
    · exact .inl h
    · obtain ⟨h1, h2⟩ := kdfExtract_injective (hu_eq.symm.trans hu'')
      exact .inr ⟨s', i', hu_eq, hs, hi, h1 ▸ hs'', h2 ▸ hi''⟩
  · exact absurd hi (h7 b1)
  · exact .inr ⟨s', i', hu_eq, hs, hi, hs', hi'⟩

private theorem peel_bobChain_chainKeyAtKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace} {keys' : HandshakeKeys} {msg' : TRSignalMsg}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (hSP : SeedSepAKBobKg interp S g T (BobQKg keys' msg')) :
    ∀ (j : Nat) {u : DY.Bytes}, u.AttackerKnows T → (gamma' interp S g u).shape = (gamma' interp S g (chainKeyAt
          (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)).shape →
      (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j).AttackerKnows T ∨
      ∃ u₀ : DY.Bytes, u₀.AttackerKnows T ∧ (gamma' interp S g u₀).shape =
          (gamma' interp S g (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2).shape
  | 0, u, hu, hsh => .inr ⟨u, hu, hsh⟩
  | j + 1, u, hu, hsh => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hsh ⊢
    have hQv : BobQKg keys' msg' (DY.KdfExtract.kdfExtract (chainKeyAt
            (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)
          (litByte 2)) :=
      .inl ⟨j + 1, false, (chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩
    rcases peel_stepAK_bobKg hreach hSP hQv (no7_lit interp S g _) hu hsh with
      h | ⟨s', _, _, hs, -, hs', -⟩
    · exact .inl h
    · rcases peel_bobChain_chainKeyAtKg hreach hSP j hs' hs with h | h
      · exact .inl (ak_hmac h (ak_lit _))
      · exact .inr h

private theorem ikmHolesKemK_bobPreKeyIkmKg
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} (hpq : bobPqskTerm? ks kid = some pqskTerm)
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hek_ak : x'.ek.AttackerKnows (runTraceN ks ss)) (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : AliceKemLen32 interp S g (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.IkmHolesKemK interp S g (runTraceN ks ss)
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) := by
  obtain ⟨⟨t_pq, hpq_eq⟩, hpqpk_ak⟩ := pqpk_attackerKnows_of_bobPqskTerm? hwf ss hpq
  refine ⟨agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32),
    agree x'.ek (randTerm 5 32), agree x'.ek (randTerm 10 32),
    opkTerm?.map (agree x'.ek ·), bobKemShareKg pqskTerm x'.ct, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32)), 10, rfl, attackerKnows_x25519Key
        (attackerKnows_of_at?_network (runTraceN_at?_2 hwf ss))⟩
  · exact ⟨DY.X25519.normalizeX25519Key x'.ek, 5, rfl, attackerKnows_x25519Key hek_ak⟩
  · exact ⟨DY.X25519.normalizeX25519Key x'.ek, 10, rfl, attackerKnows_x25519Key hek_ak⟩
  · intro d hd
    rcases hopk_valid with rfl | ⟨oidx, _, rfl⟩
    · cases hd
    · simp only [Option.map_some, Option.some.injEq] at hd; subst hd
      exact ⟨DY.X25519.normalizeX25519Key x'.ek, 22 + 10 * oidx, rfl, attackerKnows_x25519Key hek_ak⟩
  · exact Symbolic.Swarm.CREF.TR.G1.Spine.kemKnownFromTwin_bobKemShare interp S g hreach
      halice_len32 hpq_eq hct_ak hpqpk_ak

private theorem rpkKg_not_bsG1cOwnKeyCase {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (halice_len32 : AliceKemLen32 interp S g (runTraceN ks ss))
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} (hpq : bobPqskTerm? ks kid = some pqskTerm)
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {seed' salt' : DY.Bytes} {c' : RecvChain}
    (hek_ak : x'.ek.AttackerKnows (runTraceN ks ss)) (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (hmsg_ak : x'.msg.AttackerKnows (runTraceN ks ss)) (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hseed_ak : ¬ seed'.AttackerKnows (runTraceN ks ss))
    (hCase : BsG1cOwnKeyCaseKg interp ks S g ss msg' seed' salt') : False := by
  let T := runTraceN ks ss
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hrk_ak : msg'.ratchetKey.AttackerKnows T :=
    (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).1
  obtain ⟨salt₁, inp₀, _, _, hmac₀, hinp_ak, hsh⟩ := hCase
  obtain ⟨ck₁, hseed'_kdf, _⟩ := Symbolic.Swarm.CREF.MacInv.consumeMessageKey_eq_some_kdfExtract _ _ _ _ hcmk
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh⟩ :=
    hmac_wire_attackerKnows_inv_memo_of_kdf_kg interp S g hreach x'.msg msg' hparse ck₁ salt₁ seed'
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) inp₀ hseed'_kdf hinp_ak hsh
  have halice_slot : ∀ t, AliceSlot T t → (gamma interp S g (randTerm (t + 1) 32)).length = 32 := by
    intro t hs
    obtain ⟨_, _, _, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, _, _, hevA⟩ := hs
    exact halice_len32 t a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ hevA
  have hSP := seedSepAK_bobQKg interp hwf S g hnc pqskTerm hopk_valid msg' hreach hct_ak halice_slot
  let j₀ := msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat
  have hseed_eq : seed' = DY.KdfExtract.kdfExtract (chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
      (litByte 1) :=
    (consumeMessageKey_eq_spine hcmk).1
  have hseed₀_sh' : (gamma' interp S g seed₀).shape = (gamma' interp S g (DY.KdfExtract.kdfExtract (chainKeyAt
          (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
        (litByte 1))).shape := hseed_eq ▸ hseed₀_sh
  have hQ_seed : BobQKg keys' msg' (DY.KdfExtract.kdfExtract (chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
      (litByte 1)) := .inl ⟨j₀, true, rfl⟩
  rcases peel_stepAK_bobKg hreach hSP hQ_seed (no7_lit interp S g _) hseed₀_ak hseed₀_sh' with
      h | ⟨s₁, _, _, hs₁_sh, -, hs₁_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ h)
  rcases peel_bobChain_chainKeyAtKg hreach hSP j₀ hs₁_ak hs₁_sh with hck_ak | ⟨u₀, hu₀_ak, hu₀_sh⟩
  · exact hseed_ak (hseed_eq ▸ ak_hmac hck_ak (ak_lit _))
  have hQ_cc : BobQKg keys' msg' (DY.KdfExtract.kdfExtract (DY.Libsignal.TripleRatchet.hmac keys'.rk
        (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
      (DY.Concat.concat (hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac keys'.rk
            (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
          (DY.Libsignal.TripleRatchet.lit "WhisperRatchet"))
        (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
          (litByte 2)))) := .inl ⟨0, false, rfl⟩
  rcases peel_stepAK_bobKg hreach hSP hQ_cc (Symbolic.Swarm.CREF.TR.G1.Spine.no7_wr2 interp S g _) hu₀_ak hu₀_sh with
      hcc_ak | ⟨s₂, _, _, hs₂_sh, -, hs₂_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ ak_hmac (attackerKnows_chainKeyAt_srk j₀ hcc_ak) (ak_lit _))
  have hd_hole : Symbolic.Swarm.CREF.TR.G1.Spine.DhHoleK (·.AttackerKnows T)
      (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)) :=
    ⟨DY.X25519.normalizeX25519Key msg'.ratchetKey, 10, rfl, attackerKnows_x25519Key hrk_ak⟩
  obtain ⟨rk', _, _, hrk'_sh, hrk'_ak, hd_ak⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_rk interp S g hreach hd_hole hs₂_ak hs₂_sh
  let ikm := pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
    (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)
  have hrk_eq : keys'.rk = DY.KdfExtract.kdfExtract (DY.Libsignal.TripleRatchet.hmac zeroSalt ikm)
      (DY.Concat.concat pqxdhLabel (litByte 1)) := rfl
  have hQ_rk : BobQKg keys' msg' (DY.KdfExtract.kdfExtract (DY.Libsignal.TripleRatchet.hmac zeroSalt ikm)
      (DY.Concat.concat pqxdhLabel (litByte 1))) :=
    .inr hrk_eq.symm
  rcases peel_stepAK_bobKg hreach hSP hQ_rk (Symbolic.Swarm.CREF.TR.G1.Spine.no7_x1 interp S g _) hrk'_ak hrk'_sh with
      hrk_ak' | ⟨s₃, _, _, hs₃_sh, -, hs₃_ak, -⟩
  · have hcc_ak : (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
      ak_hkdfBlock2 (ak_hmac (hrk_eq ▸ hrk_ak') hd_ak) (ak_lit _)
    exact hseed_ak (hseed_eq ▸ ak_hmac (attackerKnows_chainKeyAt_srk j₀ hcc_ak) (ak_lit _))
  have hikm_ak : ikm.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_ikm interp S g hreach
      (ikmHolesKemK_bobPreKeyIkmKg interp hwf S g hpq hopk_valid hreach hek_ak hct_ak halice_len32)
      hs₃_ak hs₃_sh
  have hrk_ak' : keys'.rk.AttackerKnows T :=
    hrk_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock1 (ak_hmac (ak_lit _) hikm_ak) (ak_lit _)
  have hcc_ak : (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
    ak_hkdfBlock2 (ak_hmac hrk_ak' hd_ak) (ak_lit _)
  exact hseed_ak (hseed_eq ▸ ak_hmac (attackerKnows_chainKeyAt_srk j₀ hcc_ak) (ak_lit _))

/-! ### 5B.5 Assembly (`rpkKg_exactRep_of_not_bobStartCollision`) -/

private theorem rpkKg_exactRep_of_not_bobStartCollision {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg} {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁) {x' : PreKeyRepKg}
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b)
    (hnbsc : ¬ DY.Libsignal.Composed.Refinement.Keygen.BobSessionStartCollidesOrImplicitRejectsOnKeygen
      interp kyber1024KeyPair ks (realOpaqueSem interp) g' (runTraceN ks ss') vis'
      (honestSaltsOfKeygen ks ss') q x') :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain) (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b ∧
      isCanonicalKey x.ek = true ∧
      parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss') ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∧
      errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interp (realOpaqueSem interp) g' m = pt := by
  have hreach := runTraceN_reachable_of_explains hex'
  have hnc := no_registerCorrupt_of_matchesEventsAtKeygen hex'.2.2.2.2
  have hsetup := hex'.2.1
  have hx'_mem := hx'
  obtain ⟨hek'_ak, hct'_ak, hmsg'_ak, _, _, _, _⟩ := hx'
  obtain ⟨_, _, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'_mem
  obtain ⟨msg', hparse, _, hm_g, hspqr_f, _, hrk_g, _, _, _⟩ := hFaith
  have hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x' :=
    fun h => hnbsc (Or.inl h)
  have hnbsc_m : ¬ (MemoCollisionOnKeygen interp ks (realOpaqueSem interp) g'
          (fun u => u.AttackerKnows (runTraceN ks ss')) (runTraceN ks ss') vis'
          ([x'.ek, x'.ct, x'.msg] ++ (bobTrialsKeygen ks (runTraceN ks ss') q x' msg').flatMap
              (trialTermsKg (honestSaltsOfKeygen ks ss') msg'))
          [] ∨
        MacTagForgeryOrCollisionKg interp (realOpaqueSem interp) g' (fun u => u.AttackerKnows (runTraceN ks ss'))
          (honestSaltsOfKeygen ks ss') msg'
          (bobTrialsKeygen ks (runTraceN ks ss') q x' msg')) := by
    intro h
    apply hnbsc
    right
    rw [hparse]
    exact h
  have hNotMemo := fun h => hnbsc_m (Or.inl h)
  have hNotOwn := fun h => hnbsc_m (Or.inr h)
  obtain ⟨hopk_q, hpq_q, hguard⟩ := bobTrialGuardKg_of_contract hcontracts hwf hstepInv hc hex' hnrc' hx'_mem hparse
  obtain ⟨c', stSpqr', salt', seed', hcmk', hspqr', _, _, _, hmac_T_gamma, hdec_wire⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc hnk hx'_mem hparse
  have hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false :=
    x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
      (realOpaqueSem interp) g' (by rw [hrk_g]; exact hc.rk_not_low)
  have hpt_vis : ∀ v ∈ vis', v.kind = .pt → ∃ idx, v.terms = [randTerm idx 32] :=
    fun v hv hk => ptEntry_mem_vis_is_randTerm32 hex'.2.2.2.2 v hv hk
  have hmac_len8 : (gamma interp (realOpaqueSem interp) g' msg'.mac).length = 8 := by
    rw [hm_g]
    have htry := signalMessage_tryFrom_ok_serialized_and_len hc.tryFrom_ok
    have hge8 : 8 ≤ q.message.length := by
      have := htry.2; omega
    rw [List.length_drop]; omega
  have hmac_ne_nil : gamma interp (realOpaqueSem interp) g' msg'.mac ≠ [] := by
    intro hnil; rw [hnil] at hmac_len8; cases hmac_len8
  have hns_mac : notSpqrHeaded msg'.mac := by
    unfold spqrHeadedKg at hspqr_f
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hspqr_f
    unfold notSpqrHeaded
    simp [hspqr_f]
  have hpt_mac : msg'.mac ∉ plaintextTermsKg vis' := by
    intro hmem
    unfold plaintextTermsKg at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨v, hv_filt, hv_t⟩ := hmem
    rw [List.mem_filter] at hv_filt
    obtain ⟨idx, hterms⟩ := hpt_vis v hv_filt.1 (by simpa using hv_filt.2)
    rw [hterms, List.mem_singleton] at hv_t
    have hle8 := (Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_some_concat_and_mac_length_le_8_tr32 hparse).2
    rw [hv_t, Symbolic.Swarm.CREF.TR.G1.length_randTerm32_tr32] at hle8
    omega
  have halice_len32 : AliceKemLen32 interp (realOpaqueSem interp) g' (runTraceN ks ss') :=
    aliceKemLen32_of_explainsKeygen hex'
  have halice_slot : ∀ t, AliceSlot (runTraceN ks ss') t →
      (gamma interp (realOpaqueSem interp) g' (randTerm (t + 1) 32)).length = 32 := by
    intro t hs
    obtain ⟨_, _, _, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, _, _, hevA⟩ := hs
    exact halice_len32 t a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ hevA
  have hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32) := by
    rcases hc.opk_cases with ⟨_, h0, _⟩ | ⟨oidx, hoidx, _, h1, _, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨oidx, hoidx, h1⟩
  rcases bsKg_g1a_case_split interp ks (realOpaqueSem interp) g' ss' vis' q x' msg' pqskTerm opkTerm?
      stSpqr' salt' seed' c' hreach hmsg'_ak hopk_q hpq_q hguard hparse hcmk' hspqr' hmac_ne_nil
      hns_mac hpt_mac hpt_vis hNotMemo hNotOwn hmac_T_gamma with
      hseed_ak | hG1b | hG1c
  · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hsetup hc hnk hx'_mem hparse hcmk' hspqr' hlow' hseed_ak
  · exact rpkKg_bsG1bHonestSendCase hcontracts hwf hreach hnc halice_slot hc hx'_mem hparse hcmk'
      hspqr' hlow' hdec_wire hG1b
  · by_cases hseed_ak : seed'.AttackerKnows (runTraceN ks ss')
    · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hsetup hc hnk hx'_mem hparse hcmk' hspqr' hlow' hseed_ak
    · exact False.elim (rpkKg_not_bsG1cOwnKeyCase hwf hreach hnc halice_len32 hc.pqsk_eq hopk_valid
        hek'_ak hct'_ak hmsg'_ak hparse hcmk' hseed_ak hG1c)

/-! ## 6. Step Execution, `CBadSigmaFrame` Transfer, and `rpkKg_bobStart_step_explains` -/

/-! ### 6.1 Step Execution, `stepView`, `StepsWF`, `StepsStateFaithfulN`, and Non-Event Appends -/

private theorem step_le_next_kg (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property

private theorem step_network_next_kg (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  let inst : HasStep DY.Network.reachability DY.Libsignal.Composed.reachability := inferInstance
  have hstep : DY.Libsignal.Composed.reachability.step (Step.network msg).toInput =
      DY.Network.reachability.step msg := inst.pf_step msg
  unfold Step.next
  rw [hstep]
  simp only [DY.Network.reachability, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]

private theorem step_network_preCond_kg {msg : DY.Bytes} {tr : ExecTrace}
    (h : msg.AttackerKnows tr) : (Step.network msg).PreCond tr := by
  let inst : HasStep DY.Network.reachability DY.Libsignal.Composed.reachability := inferInstance
  exact (inst.pf_pre msg tr).mp h

private theorem step_bobStart_preCond_kg (b a : Participant) (kh : BobKeyHandles)
    (regIdxA : Nat) (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).PreCond tr := by
  let inst : HasStep DY.Libsignal.Composed.bobStart.reachability DY.Libsignal.Composed.reachability := inferInstance
  exact (inst.pf_pre (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr).mp trivial

private theorem step_bobStart_run_kg {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {ret : Nat} {tr tr' : ExecTrace}
    (h : Symbolic.Swarm.CREF.BobRuns (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr ret tr') :
    (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true ∧
      (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr = tr' := by
  let inst : HasStep DY.Libsignal.Composed.bobStart.reachability DY.Libsignal.Composed.reachability := inferInstance
  have hstep : DY.Libsignal.Composed.reachability.step (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).toInput =
      DY.Libsignal.Composed.bobStart.reachability.step (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) :=
    inst.pf_step (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx)
  refine ⟨?_, ?_⟩
  · unfold Step.ok
    rw [hstep]
    change ((DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).1.isSome = true
    rw [h.1]; rfl
  · unfold Step.next
    rw [hstep]
    change ((DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val = tr'
    exact h.2

private theorem stepView_bobStart_eq_move_vis_kg {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace} {wrapped : Bool}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain} {spqr' key seed pqSalt m : DY.Bytes}
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true)
    (hnext_s : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m)
    (hnext_m : (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m) :
    stepView (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr wrapped =
      (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).vis tr := by
  unfold stepView DY.Libsignal.Composed.Refinement.Move.vis
  dsimp only
  simp only [hok, ↓reduceIte, hnext_s, hnext_m]
  have hlen : (DY.Libsignal.Composed.Refinement.bobVis tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) mh
      (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)).length = 3 := by
    unfold DY.Libsignal.Composed.Refinement.bobVis DY.Libsignal.Composed.Refinement.rngEntry
    rw [Symbolic.Swarm.CREF.CliPure.newRandoms_bobStartTr, Symbolic.Swarm.CREF.CliPure.receivedPlaintext_bobStartTr]
    rfl
  rw [List.take_of_length_le (Nat.le_of_eq hlen)]

private abbrev stepsWF_append_iff_kg := @Symbolic.Proofs.Keygen.SlotEnv.stepsWF_append_iff
private abbrev stepsStateFaithfulN_append_noLoad_kg :=
  @Symbolic.Proofs.Keygen.SlotEnv.stepsStateFaithfulN_append_noLoad

private theorem getKey_eq_some_of_at?_kg {tr : ExecTrace} {b : Participant} {idx : Nat}
    {k : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes} (hat : tr.at? idx = some (StE b { kind := k, sk := sk })) :
    ((DY.Libsignal.PQXDH.getKey b idx k).run tr).1 = some sk := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst,
    Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_snd]
  have hat' : (tr.at? idx : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) =
      some ⟨⟨b, { kind := k, sk := sk }⟩⟩ := hat
  rw [hat']
  simp only [↓reduceIte, _root_.guard, DY.Traceful.run_eq_1]
  rfl

private theorem getEventAt_pq_append_net_eq_none (tr : ExecTrace) (msg : DY.Bytes) :
    (tr.append (NetE msg)).getEventAt PQXDHEvent tr.length = none := by
  simp only [DY.Trace.getEventAt_eq_1]
  have h1 : ((tr.append (NetE msg)).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      none := by
    cases h : ((tr.append (NetE msg)).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some e =>
      rcases Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.at?_append_cases h with ⟨hlt, _⟩ | ⟨_, hproj⟩
      · exact False.elim (Nat.lt_irrefl _ hlt)
      · cases hproj
  rw [h1]

private theorem getEventAt_pq_append_net_lt {tr : ExecTrace} {msg : DY.Bytes} {i : Nat} (hi : i < tr.length) :
    (tr.append (NetE msg)).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [at?_append_of_lt tr (NetE msg) hi]

private theorem bobDoneLrBaseKeysKg_append_net (tr : ExecTrace) (msg : DY.Bytes) :
    bobDoneLrBaseKeysKg (tr.append (NetE msg)) = bobDoneLrBaseKeysKg tr := by
  unfold bobDoneLrBaseKeysKg
  have hlen : (tr.append (NetE msg)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    getEventAt_pq_append_net_eq_none, List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  rw [getEventAt_pq_append_net_lt (List.mem_range.mp hi)]

private theorem bobDonePqPksKg_append_net (tr : ExecTrace) (msg : DY.Bytes) :
    bobDonePqPksKg (tr.append (NetE msg)) = bobDonePqPksKg tr := by
  unfold bobDonePqPksKg
  have hlen : (tr.append (NetE msg)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    getEventAt_pq_append_net_eq_none, List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  rw [getEventAt_pq_append_net_lt (List.mem_range.mp hi)]

private theorem cBadSigmaFrame_symm {g₁ g₂ : Ghost} {n : Nat} (hfr : CBadSigmaFrame g₁ g₂ n) :
    CBadSigmaFrame g₂ g₁ n :=
  ⟨fun ts hts len => (hfr.1 ts hts len).symm, hfr.2.symm⟩

private theorem randTerm_inj_kg {ts₁ n₁ ts₂ n₂ : Nat} (h1 : n₁ ≠ 0) (h2 : n₂ ≠ 0)
    (heq : randTerm ts₁ n₁ = randTerm ts₂ n₂) : ts₁ = ts₂ ∧ n₁ = n₂ := by
  have _ := h1; have _ := h2
  have hview := congrArg (fun b => DY.Bytes.view? b DY.Random.Random) heq
  simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq] at hview
  injection hview with hts hn
  exact ⟨hts, hn⟩

private theorem lt_of_stampsLt_randTerm_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts k n : Nat} (hn : n ≠ 0) (h : StampsLt interp S g ts (randTerm k n)) :
    k < ts := by
  have hmem : (randTerm k n, (gamma' interp S g (randTerm k n)).shape,
      (gamma' interp S g (randTerm k n)).bytes) ∈ (gamma' interp S g (randTerm k n)).memo := by
    unfold randTerm
    rw [gamma'_pack_random]
    simp [concretizeRandom, hn, node]
  exact h (randTerm k n) _ _ ⟨k, n⟩ hmem (DY.BytesView.view_pack _)

/-! ### 6.2–6.3 Shared `DyWP.GhostFrame` Transfer & Snoc Bridges -/

private theorem gammaAgreeLt_of_cBadSigmaFrame {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts) :
    Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt interp S g₁ g₂ ts :=
  Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_of_addr_sigma interp S hfr.2 (fun i hi => funext (hfr.1 i hi))

private theorem gammaAgreeLt_rev_of_cBadSigmaFrame {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts) :
    Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt interp S g₂ g₁ ts :=
  Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_rev_of_addr_sigma interp S hfr.2 (fun i hi => funext (hfr.1 i hi))

private theorem ghostAndSemMatchKeygenSetup_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts) (hle : (setupTraceN ks).length ≤ ts)
    (hsetup : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g₁) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g₂ := by
  refine ⟨fun p hp => ?_, hsetup.2⟩
  have hlt : p.1 < (setupTraceN ks).length := by
    unfold setupRandomsAtN newIndices at hp
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hp
    simp only [DY.Trace.length_eq_1, List.mem_range', Nat.zero_add, Nat.sub_zero] at hi
    obtain ⟨i₁, hi₁, rfl⟩ := hi
    cases hat : ((setupTraceN ks).at? (1 * i₁) : Option DY.Random.ExecEntryT) with
    | none => rw [hat] at he; cases he
    | some e =>
      rw [hat] at he; simp only [Option.map_some, Option.some.injEq] at he
      rw [← he]; simpa using hi₁
  rw [hfr.1 p.1 (Nat.lt_of_lt_of_le hlt hle) p.2]
  exact hsetup.1 p hp

private theorem ghostWFKeygen_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} {vis : List VisEntry} (hfr : CBadSigmaFrame g₁ g₂ ts)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v)
    (hgwf : GhostWFKeygen ks g₁ vis) :
    GhostWFKeygen ks g₂ vis := by
  refine ⟨fun v hv hk k n hn hmem => ?_, fun t => by rw [hfr.2]; exact hgwf.2.1 t, fun v hv hk => ?_⟩
  · have hlt := Symbolic.Proofs.DyWP.GhostFrame.lt_of_stampsLt_randTerm hn ((hvis v hv).1 _ hmem)
    rw [hfr.1 k hlt n]; exact hgwf.1 v hv hk k n hn hmem
  · exact ⟨fun hlay ek ct msg pm ht hp => by rw [hfr.2]; exact (hgwf.2.2 v hv hk).1 hlay ek ct msg pm ht hp,
      fun hlay msg pm ht hp => by rw [hfr.2]; exact (hgwf.2.2 v hv hk).2 hlay msg pm ht hp⟩

private theorem matchesEventsAtKeygen_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {initIds bobBk tr ss evs vis} (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability) (hwf : StepsWF ss tr)
    (hlen : (runSteps ss tr).length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
  Symbolic.Proofs.DyWP.GhostFrame.visStampsLt_of_matchesEventsAtKeygen hlen htr hReach hwf (DY.Trace.le_refl _) hme

private theorem preKeyRepOnKeygen_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g₁ ts tr) {b : HwBytes} {x : PreKeyRepKg}
    (hx : x ∈ preKeyRepresentationsOnKeygen interp ks S g₁ tr b) :
    x ∈ preKeyRepresentationsOnKeygen interp ks S g₂ tr b :=
  (Symbolic.Proofs.DyWP.GhostFrame.preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr).mpr hx

private theorem freshKyberPreKeyOnKg_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {tr : ExecTrace} (hReach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hlen : tr.length ≤ ts) {p : PreKeyFields} (hf : FreshKyberPreKeyOnKg interp ks S g₁ tr p) :
    FreshKyberPreKeyOnKg interp ks S g₂ tr p := by
  unfold FreshKyberPreKeyOnKg at hf ⊢
  cases hp : p.kyberPreKeyId with
  | none => rw [hp] at hf; exact hf
  | some kid =>
    rw [hp] at hf; dsimp only at hf ⊢
    by_cases h1 : kid = 1#32
    · simp only [h1, ↓reduceIte] at hf ⊢
      intro ek hek
      have htr := traceEntriesLt_of_reachable interp S g₁ ts hReach hlen
      rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga (Symbolic.Proofs.DyWP.GhostFrame.stampsLt_bobDoneLrBaseKeysKg htr hek)]
      exact hf ek hek
    · simp only [h1, ↓reduceIte] at hf ⊢; exact hf

private theorem matchesEventsAtKeygen_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts) {initIds bobBk tr ss evs vis}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g₁ initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability) (hwf : StepsWF ss tr)
    (hlen : (runSteps ss tr).length ≤ ts) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g₂ initIds bobBk tr ss evs vis := by
  have htr := traceEntriesLt_of_reachable interp S g₁ ts (runSteps_reachable ss tr hReach hwf) hlen
  have hvis := matchesEventsAtKeygen_visStampsLt hme hReach hwf hlen htr
  exact Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_congr_of_stampsLt
    (gammaAgreeLt_of_cBadSigmaFrame hfr) htr hvis hme

private def stepBundleIdsKg (initIds : Option BundlePreKeyIdsKg) : CliEventKg → Option BundlePreKeyIdsKg
  | .run ev =>
    match ev.exit with
    | some (0, _) => DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds ev
    | _ => initIds
  | .env _ => initIds
  | .clear _ => initIds

private theorem foldl_stepBundleIdsKg_eq_finalInitIdsKg :
    ∀ (evs : List CliEventKg) (initIds : Option BundlePreKeyIdsKg),
      evs.foldl stepBundleIdsKg initIds = Symbolic.Proofs.DyWP.GhostFrame.finalInitIdsKg initIds evs
  | [], _ => rfl
  | .run ev :: rest, initIds => by
    simp only [List.foldl_cons, stepBundleIdsKg, Symbolic.Proofs.DyWP.GhostFrame.finalInitIdsKg,
      Symbolic.Proofs.DyWP.GhostFrame.nextBundleIdsOfEventKg]
    cases ev.exit with
    | none => exact foldl_stepBundleIdsKg_eq_finalInitIdsKg rest initIds
    | some p =>
      rcases p with ⟨code, out⟩
      cases code with
      | zero => exact foldl_stepBundleIdsKg_eq_finalInitIdsKg rest _
      | succ _ => exact foldl_stepBundleIdsKg_eq_finalInitIdsKg rest initIds
  | .env _ :: rest, initIds => foldl_stepBundleIdsKg_eq_finalInitIdsKg rest initIds
  | .clear _ :: rest, initIds => foldl_stepBundleIdsKg_eq_finalInitIdsKg rest initIds

private theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEventKg} {ev : RunEvent} {vis v : List VisEntry}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
      (runSteps pre (runSteps ss tr)) s ev v
      (evs.foldl stepBundleIdsKg initIds) (evs.foldl (nextBobBaseKeyKg ks) bobBk)) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ pre ++ [s])
      (evs ++ [.run ev]) (vis ++ v) := by
  rw [foldl_stepBundleIdsKg_eq_finalInitIdsKg] at hrm
  simpa [List.append_assoc] using Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_snoc_run1 hpre hme hrm

private theorem kyberMismatchOnKeygen_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts) {p : PreKeyFields} {x : PreKeyRepKg}
    (hct : StampsLt interp S g₁ ts x.ct) (hkm : KyberMismatchOnKeygen interp kemKeyGen ks S g₁ p x) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g₂ p x :=
  (Symbolic.Proofs.DyWP.GhostFrame.kyberMismatchOnKeygen_congr_of_gammaAgree hga hct).mpr hkm

private theorem not_readCollisionKeygen_snoc_bobStart {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} (_hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics}
    {g' g_out : Ghost} {ts : Nat} {ss' pre : List Step} {sBob : Step}
    {evs₁ : List CliEventKg} {ev₀ : RunEvent} {vis' : List VisEntry} (hfr : CBadSigmaFrame g' g_out ts)
    (hwf' : ModelRunWFN ks ss')
    (hme' : MatchesEventsAtKeygen interp kemKeyGen ks S g' none none (setupTraceN ks) ss' evs₁ vis')
    (hlen' : (runTraceN ks ss').length ≤ ts) (hpre_inv : ∀ u ∈ pre, u.cls = .invisible)
    (_hpre_no_col : ∀ u ∈ pre, ∀ tr vis salts inp,
      ¬ DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
          interp kemKeyGen ks S g_out tr vis salts inp u)
    (hsBob_no_col : ∀ vis₁, ¬ DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
          interp kemKeyGen ks S g_out (runTraceN ks (ss' ++ pre)) vis₁
          (honestSaltsOfKeygen ks (ss' ++ pre))
          ev₀.input sBob)
    (hsBob_vis : sBob.cls ≠ .invisible) (hnrc' : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g_out (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev₀]) := by
  have htr' := traceEntriesLt_of_reachable interp S g' ts
    (runSteps_reachable ss' (setupTraceN ks) hwf'.2.1 hwf'.2.2.1) hlen'
  have hnrc_out : ¬ ReadCollisionKeygen interp kemKeyGen ks S g_out ss' evs₁ :=
    Symbolic.Proofs.DyWP.GhostFrame.readCollisionKeygen_congr_of_gammaAgree
      (gammaAgreeLt_of_cBadSigmaFrame hfr) (gammaAgreeLt_rev_of_cBadSigmaFrame hfr)
      hwf' hlen' htr' hnrc'
  have hme_out := matchesEventsAtKeygen_transfer hfr hme' hwf'.2.1 hwf'.2.2.1 hlen'
  have hsalts := Symbolic.Proofs.DyWP.GhostFrame.honestSaltsOfKeygen_append_invisible ks ss' pre hpre_inv
  exact Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
    hme_out hnrc_out hpre_inv hsBob_vis (by rw [← hsalts]; exact hsBob_no_col vis')

/-! ### 6.4 Single-Step Bob `bobStart` Explanation (`rpkKg_bobStart_step_explains`) -/

private theorem rpkKg_bobStart_step_explains {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB : PqParty} {c : CliCallKg} {out : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes} (hbob : c.party = ks.bob)
    (hcmd : ∃ peer, c.cmd = .recv peer) (hcoins : c.coins.length = 32)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p → ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    (hfresh : FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q)
    {x : PreKeyRepKg} {msg : TRSignalMsg} {c_out : RecvChain} {spqr_out salt seed pqSalt m : DY.Bytes}
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x)
    (hx_mem : x ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin)
    (hcan : isCanonicalKey x.ek = true) (hparse : parseTrSignalMsg x.msg = some msg)
    (hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
      some (seed, c_out))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
      spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
      some (spqr_out, salt))
    (hpq_ak : pqSalt.AttackerKnows (runTraceN ks ss')) (hmac : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire)
    (hdec : errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m)
    (hm_g : gamma interp (realOpaqueSem interp) g' m = out) :
    let ev : RunEvent := runEventOfKg c (some (0, out))
    ∃ g_out ss_out vis_out, ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g_out ss_out vis_out (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g_out ss_out (evs₁ ++ [.run ev]) := by
  intro ev
  let S := realOpaqueSem interp
  let tr0 := runTraceN ks ss'
  let tr1 := (Step.network x.ek).next tr0
  let tr2 := (Step.network x.ct).next tr1
  let tr3 := (Step.network x.msg).next tr2
  let tr4 := (Step.network pqSalt).next tr3
  let pre : List Step := [.network x.ek, .network x.ct, .network x.msg, .network pqSalt]
  let kh := bobKeyHandlesOf kpkId q.preKeyId
  let mh : PreKeyMsgHandles := ⟨tr0.length, tr1.length, tr2.length⟩
  let pqIdx : Nat := tr3.length
  let sBob : Step := Step.bobStart ks.bob ks.alice kh 1 mh pqIdx (preKeySpqrIndex q)
  let g_out : Ghost := { g' with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g'.σ tr4.length 32 c.coins }
  have htr1 : tr1 = tr0.append (NetE x.ek) := step_network_next_kg x.ek tr0
  have htr2 : tr2 = tr1.append (NetE x.ct) := step_network_next_kg x.ct tr1
  have htr3 : tr3 = tr2.append (NetE x.msg) := step_network_next_kg x.msg tr2
  have htr4 : tr4 = tr3.append (NetE pqSalt) := step_network_next_kg pqSalt tr3
  have htr4_eq : tr4 = runSteps pre tr0 := rfl
  have hle01 : tr0 ≤ tr1 := step_le_next_kg _ _
  have hle12 : tr1 ≤ tr2 := step_le_next_kg _ _
  have hle23 : tr2 ≤ tr3 := step_le_next_kg _ _
  have hle34 : tr3 ≤ tr4 := step_le_next_kg _ _
  have hle04 : tr0 ≤ tr4 := DY.Trace.le_trans _ _ _ hle01
    (DY.Trace.le_trans _ _ _ hle12 (DY.Trace.le_trans _ _ _ hle23 hle34))
  have hle_setup0 : setupTraceN ks ≤ tr0 := runSteps_le ss' (setupTraceN ks)
  have hle_setup4 : setupTraceN ks ≤ tr4 := DY.Trace.le_trans _ _ _ hle_setup0 hle04
  have hlen04 : tr0.length ≤ tr4.length := DY.Trace.length_le _ _ hle04
  have hlen_setup4 : (setupTraceN ks).length ≤ tr4.length := DY.Trace.length_le _ _ hle_setup4
  have hfr : CBadSigmaFrame g' g_out tr4.length :=
    Symbolic.Swarm.CREF.cBadSigmaFrame_updateFreshAt g' (Nat.le_refl _) 32 c.coins
  have hga := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  have hReach0 : tr0.Reachable DY.Libsignal.Composed.reachability := runTraceN_reachable_of_explains hex'
  have ⟨hek_ak0, hct_ak0, hmsg_ak0, hmatch0, p_f, hp_f, hfaith0⟩ := hx_mem
  cases hc.parse_eq.symm.trans hp_f
  have ⟨msg_f, hparse_f, _, _, _, _, _, _, _, hver_f⟩ := hfaith0
  rw [hparse] at hparse_f; cases hparse_f
  have hver : msg.version = messageVersion := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change msg.version.toNat = messageVersion.toNat
    rw [hver_f, hc.inner_ver]; rfl
  have hwf_pre : StepsWF (pre ++ [sBob]) tr0 := by
    dsimp only [pre, List.cons_append, List.nil_append, StepsWF]
    refine ⟨step_network_preCond_kg hek_ak0, trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _ hle01 hct_ak0), trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _ (DY.Trace.le_trans _ _ _ hle01 hle12) hmsg_ak0), trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _
        (DY.Trace.le_trans _ _ _ hle01 (DY.Trace.le_trans _ _ _ hle12 hle23)) hpq_ak), trivial,
      step_bobStart_preCond_kg _ _ _ _ _ _ _ _, trivial, trivial⟩
  have hReach4 : tr4.Reachable DY.Libsignal.Composed.reachability :=
    runSteps_reachable pre tr0 hReach0 ((stepsWF_append_iff_kg pre [sBob] tr0).mp hwf_pre).1
  have htr4_lt := traceEntriesLt_of_reachable interp S g' tr4.length hReach4 (Nat.le_refl tr4.length)
  have htr0_lt := traceEntriesLt_of_reachable interp S g' tr4.length hReach0 hlen04
  have hopk_cond : (q.preKeyId = none ∧ opkTerm? = none) ∨
      ∃ j o, q.preKeyId = some j ∧ bobOpkTerm? ks j = some o ∧ opkTerm? = some o := by
    rcases hc.opk_cases with ⟨hp0, ho0, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · exact Or.inl ⟨hp0, ho0⟩
    · refine Or.inr ⟨BitVec.ofNat 32 (oidx + 1), randTerm (22 + 10 * oidx) 32, hp1, ?_, ho1⟩
      have hnat : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      exact bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
  obtain ⟨hik4, hspk4, hpq4, hopk4, hreg4, hbobOpk4⟩ := bobKeyHandlesOf_resolves hwf hle_setup4 hc.pqsk_eq hopk_cond
  have hek4 : tr4.at? mh.ek = some (NetE x.ek) := by
    have h1 : tr1.at? tr0.length = some (NetE x.ek) := htr1 ▸ at?_append_eq tr0 (NetE x.ek) rfl
    exact trace_at?_of_le (DY.Trace.le_trans _ _ _ hle12 (DY.Trace.le_trans _ _ _ hle23 hle34)) h1
  have hct4 : tr4.at? mh.ct = some (NetE x.ct) := by
    have h2 : tr2.at? tr1.length = some (NetE x.ct) := htr2 ▸ at?_append_eq tr1 (NetE x.ct) rfl
    exact trace_at?_of_le (DY.Trace.le_trans _ _ _ hle23 hle34) h2
  have hmsg4 : tr4.at? mh.msg = some (NetE x.msg) := by
    have h3 : tr3.at? tr2.length = some (NetE x.msg) := htr3 ▸ at?_append_eq tr2 (NetE x.msg) rfl
    exact trace_at?_of_le hle34 h3
  have hpqSalt4 : ((tr4.append (RndE 32)).append (NetE salt)).at? pqIdx = some (NetE pqSalt) := by
    have h4 : tr4.at? tr3.length = some (NetE pqSalt) := htr4 ▸ at?_append_eq tr3 (NetE pqSalt) rfl
    exact trace_at?_of_le (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr4 _) (DY.Trace.append_le _ _)) h4
  have hused4 : ∀ o, opkTerm? = some o →
      opkUsedB ((tr4.append (RndE 32)).append (NetE salt)) ks.bob (DY.DiffieHellman.dhPk o) = false := by
    intro o ho
    have h0 : opkUsedB tr0 ks.bob (DY.DiffieHellman.dhPk o) = false := by
      rcases hc.opk_cases with ⟨_, hnone, _⟩ | ⟨oidx, hoidx, _, hsome, _, hget⟩
      · rw [hnone] at ho; cases ho
      · rw [hsome] at ho; injection ho with ho'; subst ho'
        exact hstepInv.opk_unused_of_present g' ss' vis' hex' hnrc' oidx hoidx ⟨_, hget⟩
    have hrw : ∀ (t : ExecTrace) (msg₀ : DY.Bytes), opkUsedB (t.append (NetE msg₀)) ks.bob (DY.DiffieHellman.dhPk o) =
          opkUsedB t ks.bob (DY.DiffieHellman.dhPk o) :=
      fun t msg₀ => Symbolic.Swarm.CREF.bsr_opkUsedB_append_nonEvent rfl
    rw [hrw, Symbolic.Swarm.CREF.bsr_opkUsedB_append_nonEvent rfl, htr4, hrw, htr3, hrw, htr2, hrw, htr1, hrw]
    exact h0
  have hbobRuns := Symbolic.Swarm.CREF.Runs.bobStart
    hik4 hspk4 hpq4 hopk4 hreg4 hek4 hct4 hcan rfl hmsg4 hparse hver hlow hcmk hspqr hpqSalt4
    hmac hdec hused4
  obtain ⟨hok_s, hnext_s⟩ := step_bobStart_run_kg hbobRuns
  have hnext_m : (DY.Libsignal.Composed.Refinement.Move.bobStart ks.bob ks.alice kh 1 mh pqIdx
        (preKeySpqrIndex q) 3).next tr4 =
      bobStartTr tr4 ks.bob ks.alice (Symbolic.Swarm.CREF.bobOut (randTerm 5 32) (randTerm 10 32) pqskTerm opkTerm?
          (DY.DiffieHellman.dhPk (randTerm 0 32)) x.ek x.ct
          (bobHandshakeKeysKg pqskTerm opkTerm? x)) msg c_out spqr_out salt seed pqSalt m :=
    (Symbolic.Swarm.CREF.TR.Runs.bind hbobRuns (Symbolic.Swarm.CREF.TR.Runs.pure () _)).2
  let vBob := stepView sBob tr4 (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev)
  have hvBob_eq : vBob =
      [⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩,
       ⟨.rng, [randTerm tr4.length 32], .single, none⟩,
       ⟨.accept, [m], .single, some (match opkTerm?.map DY.DiffieHellman.dhPk with
           | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append
               (Symbolic.Swarm.CREF.TR.EvE (.OPKUsed ks.bob opkPk))
           | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩] := by
    dsimp only [vBob]
    rw [stepView_bobStart_eq_move_vis_kg hok_s hnext_s hnext_m]
    exact Symbolic.Swarm.CREF.CliPure.vis_bobStart hnext_m hbobOpk4 (rpk_getMessageSentAt_of_at? hek4)
      (rpk_getMessageSentAt_of_at? hct4)
      (rpk_getMessageSentAt_of_at? hmsg4)
  have hsetup_out : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g_out :=
    ghostAndSemMatchKeygenSetup_transfer hfr hlen_setup4 hex'.2.1
  have hvis'_lt := matchesEventsAtKeygen_visStampsLt hex'.2.2.2.2 hex'.2.2.2.1.2.1 hex'.2.2.2.1.2.2.1 hlen04 htr0_lt
  have hgwf_pre := ghostWFKeygen_transfer hfr hvis'_lt hex'.2.2.1
  have hgwf_out : GhostWFKeygen ks g_out (vis' ++ vBob) := by
    refine ⟨?_, hgwf_pre.2.1, ?_⟩
    · intro v hv hk k n hn hmem
      rcases List.mem_append.mp hv with hv' | hvB
      · exact hgwf_pre.1 v hv' hk k n hn hmem
      · rw [hvBob_eq] at hvB
        rcases List.mem_cons.mp hvB with rfl | hvB
        · cases hk
        · rcases List.mem_cons.mp hvB with rfl | hvB
          · simp only [List.mem_singleton] at hmem
            obtain ⟨rfl, rfl⟩ := randTerm_inj_kg hn (by decide) hmem
            simp [g_out, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt_self, hcoins]
          · simp only [List.mem_singleton] at hvB; subst hvB; cases hk
    · intro v hv hk
      rcases List.mem_append.mp hv with hv' | hvB
      · exact hgwf_pre.2.2 v hv' hk
      · rw [hvBob_eq] at hvB
        rcases List.mem_cons.mp hvB with rfl | hvB
        · cases hk
        · rcases List.mem_cons.mp hvB with rfl | hvB
          · cases hk
          · simp only [List.mem_singleton] at hvB; subst hvB; cases hk
  have hmwf_out : ModelRunWFN ks (ss' ++ pre ++ [sBob]) := by
    refine ⟨hex'.2.2.2.1.1, hex'.2.2.2.1.2.1, ?_, ?_⟩
    · rw [List.append_assoc]
      exact (stepsWF_append_iff_kg ss' (pre ++ [sBob]) (setupTraceN ks)).mpr ⟨hex'.2.2.2.1.2.2.1, hwf_pre⟩
    · rw [List.append_assoc]
      refine stepsStateFaithfulN_append_noLoad_kg hex'.2.2.2.1.2.2.2 ?_
      intro u hu
      simp only [pre, sBob, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hme_pre_out := matchesEventsAtKeygen_transfer hfr hex'.2.2.2.2 hex'.2.2.2.1.2.1 hex'.2.2.2.1.2.2.1 hlen04
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  have hev_party : ev.party = ks.bob := hbob
  have hev_cmd : ev.cmd = .recv peer := hcmd_eq
  have hev_input : ev.input = c.stdin := by
    simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq]
  have hev_kind : inputKindKg ev = .recv := by
    simp [inputKindKg, ev, runEventOfKg, hcmd_eq]
  have hev_coins : ev.coins = c.coins := rfl
  have hev_exit : ev.exit = some (0, out) := rfl
  have hx4_g' : x ∈ preKeyRepresentationsOnKeygen interp ks S g' tr4 c.stdin :=
    ⟨DY.Bytes.AttackerKnows_le _ _ _ hle04 hek_ak0, DY.Bytes.AttackerKnows_le _ _ _ hle04 hct_ak0,
     DY.Bytes.AttackerKnows_le _ _ _ hle04 hmsg_ak0, hmatch0, q, hc.parse_eq, hfaith0⟩
  have hx4_out : x ∈ preKeyRepresentationsOnKeygen interp ks S g_out tr4 c.stdin :=
    preKeyRepOnKeygen_transfer hga htr4_lt hx4_g'
  have hmatch_out := hx4_out.2.2.2.1
  have hinp_out : BytesMatchEntryKeygen interp kyber1024KeyPair ks S g_out (inputKindKg ev) ev.input
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ := by
    rw [hev_kind, hev_input]
    refine ⟨rfl, ?_⟩
    rcases hc.opk_cases with ⟨hp0, ho0, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · simp only [ho0, Option.map_none, Option.toList_none, List.append_nil]
      exact ⟨hmatch_out, q, hc.parse_eq, hp0⟩
    · simp only [ho1, Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
      refine ⟨hmatch_out, q, BitVec.ofNat 32 (oidx + 1), hc.parse_eq, hp1, ?_, ?_, ?_⟩
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]; omega
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]; omega
      · have hnat : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
        rw [hnat, Nat.add_sub_cancel]
        have hopk_t : bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) :=
          bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
        have hopk_s : keygenOpkSec? ks.coinsB ks.nB (BitVec.ofNat 32 (oidx + 1)) =
            some (keygenOpkSec ks.coinsB oidx) :=
          keygenOpkSec?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
        rw [gamma_dhPk, gamma_bobOpkTerm?_eq hwf hsetup_out hopk_t hopk_s]
        rfl
  have hcoins_ne : c.coins ≠ [] := by intro hnil; rw [hnil] at hcoins; cases hcoins
  have hdrs_out : DY.Libsignal.Composed.Refinement.Keygen.DrawsMatchKeygen interp kyber1024KeyPair ks S g_out
      [⟨.rng, [randTerm tr4.length 32], .single, none⟩] ev.coins := by
    refine ⟨[c.coins], fun p hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hcoins_ne,
      by simp [hev_coins], .cons ⟨rfl, ?_⟩ .nil⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    unfold gamma randTerm
    rw [gamma'_pack_random]
    simp [concretizeRandom, node, g_out, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt_self]
  have hm_lt : StampsLt interp S g' tr4.length m :=
    Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_symDec hdec
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg
        (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr0_lt hmsg_ak0) hparse).2.2.2.1
  have houts_out : DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen interp kyber1024KeyPair ks S g_out ev
      [⟨.accept, [m], .single, some (match opkTerm?.map DY.DiffieHellman.dhPk with
           | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append
               (Symbolic.Swarm.CREF.TR.EvE (.OPKUsed ks.bob opkPk))
           | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩]
      (evs₁.foldl stepBundleIdsKg none) := by
    simp only [DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen, hev_exit, hev_cmd]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hm_lt).trans hm_g
  have hrf_out : DY.Libsignal.Composed.Refinement.Keygen.ReadsFaithfullyKeygen interp ks S g_out tr4
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ ev.input := by
    rw [hev_input]
    exact hx4_out
  have hfresh4_g' : FreshKyberPreKeyOnKg interp ks S g' tr4 q := by
    unfold FreshKyberPreKeyOnKg at hfresh ⊢
    cases hkid : q.kyberPreKeyId with
    | none => rw [hkid] at hfresh; exact hfresh
    | some kid =>
      rw [hkid] at hfresh; dsimp only at hfresh ⊢
      by_cases h1 : kid = 1#32
      · simp only [h1, ↓reduceIte] at hfresh ⊢
        rw [htr4, bobDoneLrBaseKeysKg_append_net, htr3, bobDoneLrBaseKeysKg_append_net,
          htr2, bobDoneLrBaseKeysKg_append_net, htr1, bobDoneLrBaseKeysKg_append_net]
        exact hfresh
      · simp only [h1, ↓reduceIte] at hfresh ⊢
        cases hb : bobPqskTerm? ks kid with
        | none => rw [hb] at hfresh; exact hfresh
        | some pq =>
          rw [hb] at hfresh
          rw [htr4, bobDonePqPksKg_append_net, htr3, bobDonePqPksKg_append_net,
            htr2, bobDonePqPksKg_append_net, htr1, bobDonePqPksKg_append_net]
          exact hfresh
  have hpf_out : DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg
      interp ks S g_out tr4 (activeBobBaseKeyKg ks evs₁) sBob ev.input := by
    intro p hp
    rw [hev_input] at hp
    cases hc.parse_eq.symm.trans hp
    refine ⟨hnotActive q hc.parse_eq, freshKyberPreKeyOnKg_transfer hga hReach4 (Nat.le_refl _) hfresh4_g', ?_, ?_⟩
    · intro kid pqTerm hkid hpq
      rw [hc.kpk_q] at hkid; injection hkid with hk; subst hk
      rw [hc.pqsk_eq] at hpq; injection hpq with hpq'; subst hpq'
      exact getKey_eq_some_of_at?_kg hpq4
    · intro id opkT hid hopk
      rcases hc.opk_cases with ⟨hp0, _, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
      · rw [hp0] at hid; cases hid
      · rw [hp1] at hid; injection hid with hid'; subst hid'
        have hnat : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
        have hopk_t : bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) :=
          bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
        rw [hopk_t] at hopk; injection hopk with ho'; subst ho'
        refine ⟨24 + 10 * oidx, ?_, ?_⟩
        · simp [kh, bobKeyHandlesOf, hp1, hnat]
        · have hopk4' : tr4.at? (24 + 10 * oidx) =
              some (StE ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * oidx) 32 }) := by
            simpa [kh, bobKeyHandlesOf, hp1, ho1, hnat, StOpt] using hopk4
          exact getKey_eq_some_of_at?_kg hopk4'
  have hrm_out : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen
      interp kyber1024KeyPair ks S g_out tr4 sBob ev vBob
      (evs₁.foldl stepBundleIdsKg none) (activeBobBaseKeyKg ks evs₁) :=
    ⟨rfl, hev_party.symm ▸ rfl, by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, sBob, hev_cmd],
      rfl, hok_s, ⟨out, hev_exit⟩, rfl, _, [_], [_], hvBob_eq,
      hinp_out, hdrs_out, houts_out, hrf_out, hpf_out⟩
  have hpre_inv : ∀ u ∈ pre, u.cls = .invisible := by
    intro u hu
    simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> rfl
  have hme_out : MatchesEventsAtKeygen interp kyber1024KeyPair ks S g_out none none (setupTraceN ks)
      (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev]) (vis' ++ vBob) :=
    matchesEventsAtKeygen_snoc_run1 hme_pre_out hpre_inv hrm_out
  have hex_out : ExplainsKeygen interp kyber1024KeyPair ks kb S g_out
      (ss' ++ pre ++ [sBob]) (vis' ++ vBob) (evs₁ ++ [.run ev]) :=
    ⟨hex'.1, hsetup_out, hgwf_out, hmwf_out, hme_out⟩
  have hnrc_out : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g_out
      (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev]) := by
    refine not_readCollisionKeygen_snoc_bobStart hwf hfr hex'.2.2.2.1 hex'.2.2.2.2 hlen04
      hpre_inv ?_ ?_ (by simp [sBob, Step.cls]) hnrc'
    · intro u hu tr_u vis_u salts_u inp_u hcol
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact hcol
    · intro vis₁ hcol
      have htr_app : runTraceN ks (ss' ++ pre) = tr4 := by
        unfold runTraceN; rw [runSteps_append]; rfl
      rw [htr_app, hev_input] at hcol
      obtain ⟨p₀, ek₀, ct₀, msg₀, hp₀, _, hct₀, _, hkm₀⟩ := hcol
      cases hc.parse_eq.symm.trans hp₀
      cases (rpk_getMessageSentAt_of_at? hct4).symm.trans hct₀
      have hct_lt : StampsLt interp S g_out tr4.length (⟨ek₀, x.ct, msg₀⟩ : PreKeyRepKg).ct := by
        have htr4_out := traceEntriesLt_of_reachable interp S g_out tr4.length hReach4 (Nat.le_refl _)
        exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr4_out
          (rpk_getMessageSentAt_of_at? hct4)
      have hga_sym := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S (cBadSigmaFrame_symm hfr)
      have hkm_g' := kyberMismatchOnKeygen_of_gammaAgree hga_sym hct_lt hkm₀
      exact hnkm ((kyberMismatchOnKeygen_congr_ct (x := ⟨ek₀, x.ct, msg₀⟩) (y := x) rfl).mp hkm_g')
  exact ⟨g_out, ss' ++ pre ++ [sBob], vis' ++ vBob, hex_out, hnrc_out⟩

/-! ## 7. Top-Level Non-Promote Multi-Key Bob Pre-Key Receive Explanation (`recv_prekey_n_explained`) -/

/-- Single-step explanation for a non-promote Bob pre-key `recv` call dispatching across all
`1 + ks.nB` Kyber pre-keys (`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time) and
`ks.nB` OPKs (`1..=ks.nB`): extends an explained prefix `evs₁` to `evs₁ ++ [.run ev]` (preserving
`¬ ReadCollisionKeygen`) or triggers `NextEventCollidesKeygen` (with `¬ ActiveBobBaseKeyMatchesKg`,
`FreshKyberPreKeyOnKg`, and `KyberMismatchOnKeygen` for the chosen `kpkId`). -/
theorem recv_prekey_n_explained {Rel : Inputs → Option Outcome → Prop} (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) (accepted : List HwBytes) (stB : PqParty)
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (evs₁ : List CliEventKg) (g : Ghost) (ss : List Step) (vis : List VisEntry)
    (hexp : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs₁)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (c : CliCallKg) (code : Nat) (out : HwBytes) (hbob : c.party = ks.bob) (hcmd : ∃ peer, c.cmd = .recv peer)
    (hcoins : code = 0 → c.coins.length = 32) (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hrecvContract : BobPrekeyRecvContract stB c code out) :
    let ev : RunEvent := runEventOfKg c (some (code, out))
    (∃ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g' ss' vis' (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' (evs₁ ++ [.run ev])) ∨
    NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁ ev := by
  intro ev
  by_cases hcode : code = 0
  · subst hcode
    obtain ⟨body, q, kpkId, pqskTerm, kseed, ct_wire, opkTerm?, opkSec?, hstdin, hc, hfresh_all⟩ :=
      rpkKg_accept_contract hcontracts hmatch hwf hB hstepInv hrecvContract
    have hreps_ne : ∃ x, x ∈ preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) g (runTraceN ks ss) c.stdin :=
      rpkKg_reps_nonempty hwf hc
    by_cases hcol : DY.Libsignal.Composed.Refinement.Keygen.PreKeyStartCollidesOrRejectsKg
        interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss evs₁ c.stdin q
    · right
      obtain ⟨peer, hcmd_eq⟩ := hcmd
      have hev_cmd : ev.cmd = .recv peer := hcmd_eq
      have hev_in : ev.input = wirePrekey :: body := by
        simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq, hstdin]
      have hparse_wb : parsePreKeyWire (wirePrekey :: body) = some q := by
        rw [← hstdin]; exact hc.parse_eq
      unfold NextEventCollidesKeygen
      rw [hev_cmd, hev_in]
      refine ⟨⟨out, rfl⟩, Or.inr ⟨q, hparse_wb, Or.inr ⟨hnotActive q hc.parse_eq,
        hfresh_all g ss vis hexp hnrc, hstdin ▸ hcol⟩⟩⟩
    · left
      have hnot_all : ¬ ∀ g' ss' vis',
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ →
          ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ →
          ∀ x' ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin,
            DY.Libsignal.Composed.Refinement.Keygen.BobSessionStartCollidesOrImplicitRejectsOnKeygen
              interp kyber1024KeyPair ks (realOpaqueSem interp) g' (runTraceN ks ss') vis'
              (honestSaltsOfKeygen ks ss') q x' :=
        fun hall => hcol ⟨hreps_ne, hall⟩
      push Not at hnot_all
      obtain ⟨g', ss', vis', hex', hnrc', x', hx', hnbsc'⟩ := hnot_all
      obtain ⟨x, msg, c_out, spqr_out, salt, seed, pqSalt, m,
        hct_eq, hx_mem, hcan, hparse, hlow, hcmk, hspqr, hpq_ak, hmac, hdec, hm_g⟩ :=
        rpkKg_exactRep_of_not_bobStartCollision hcontracts hwf hstepInv hc hex' hnrc' hx' hnbsc'
      have hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x :=
        fun hkm => hnbsc' (Or.inl ((kyberMismatchOnKeygen_congr_ct hct_eq).mp hkm))
      exact rpkKg_bobStart_step_explains hwf hbob hcmd (hcoins rfl) hnotActive hstepInv hc
        hex' hnrc' (hfresh_all g' ss' vis' hex' hnrc') hnkm hx_mem hcan hparse hlow
        hcmk hspqr hpq_ak hmac hdec hm_g
  · left
    have hrej : RunRejectedKg ev := fun out' hex => by
      simp [ev, runEventOfKg] at hex
      exact hcode hex.1
    exact ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hrej hexp, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩

end Symbolic.Proofs.Keygen.RecvPrekeyN
