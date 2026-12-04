/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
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
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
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
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Proofs.Swarm.SharedLowHelpers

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

private theorem keygenIkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenIkSec coins).length = 32 := by
  unfold keygenIkSec
  rw [clamp_length]
  exact slice_length_of_le coins 0 32 (by simp [keygenCoinsLen] at h; omega)

private theorem keygenSpkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenSpkSec coins).length = 32 := by
  unfold keygenSpkSec
  rw [clamp_length]
  exact slice_length_of_le coins 36 32 (by simp [keygenCoinsLen] at h; omega)

private theorem keygenOpkSec_length {coins : HwBytes} {n k : Nat}
    (h : coins.length = keygenCoinsLen n) (hk : k < n) :
    (keygenOpkSec coins k).length = 32 := by
  unfold keygenOpkSec
  rw [clamp_length]
  exact slice_length_of_le coins (452 + 352 * k) 32 (by simp [keygenCoinsLen] at h; omega)

private theorem keygenLrKyberSeed_length (coins : HwBytes) :
    (keygenLrKyberSeed coins).length = 64 := by
  simp [keygenLrKyberSeed, DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]

private theorem keygenOtKyberSeed_length (coins : HwBytes) (k : Nat) :
    (keygenOtKyberSeed coins k).length = 64 := by
  simp [keygenOtKyberSeed, DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]

theorem keygenKyberSeed?_one (coins : HwBytes) (n : Nat) :
    keygenKyberSeed? coins n 1#32 = some (keygenLrKyberSeed coins) := by
  simp [keygenKyberSeed?]

theorem keygenKyberSeed?_ot (coins : HwBytes) {n idx : Nat} (hn : n ≤ 100) (hidx : idx < n) :
    keygenKyberSeed? coins n (BitVec.ofNat 32 (idx + 2)) = some (keygenOtKyberSeed coins idx) := by
  have hto : (BitVec.ofNat 32 (idx + 2)).toNat = idx + 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne : BitVec.ofNat 32 (idx + 2) ≠ 1#32 := by
    intro heq
    have := congrArg BitVec.toNat heq
    rw [hto] at this
    simp at this
  unfold keygenKyberSeed?
  simp only [hne, ↓reduceIte, hto]
  have hcond : 2 ≤ idx + 2 ∧ idx + 2 ≤ n + 1 := by omega
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]

theorem bobPqskTerm?_one (ks : KeygenSetup) :
    bobPqskTerm? ks 1#32 = some (randTerm 16 64) := by
  simp [bobPqskTerm?]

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

theorem keygenOpkSec?_ot (coins : HwBytes) {n idx : Nat} (hn : n ≤ 100) (hidx : idx < n) :
    keygenOpkSec? coins n (BitVec.ofNat 32 (idx + 1)) = some (keygenOpkSec coins idx) := by
  have hto : (BitVec.ofNat 32 (idx + 1)).toNat = idx + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold keygenOpkSec?
  simp only [hto]
  have hcond : 1 ≤ idx + 1 ∧ idx + 1 ≤ n := by omega
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]

theorem bobOpkTerm?_ot (ks : KeygenSetup) {idx : Nat} (hn : ks.nB ≤ 100) (hidx : idx < ks.nB) :
    bobOpkTerm? ks (BitVec.ofNat 32 (idx + 1)) = some (randTerm (22 + 10 * idx) 32) := by
  have hto : (BitVec.ofNat 32 (idx + 1)).toNat = idx + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold bobOpkTerm?
  simp only [hto]
  have hcond : 1 ≤ idx + 1 ∧ idx + 1 ≤ ks.nB := by omega
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]

private theorem keygenKyberSeed?_eq_some_iff {coins : HwBytes} {n : Nat} {kid : BitVec 32}
    {seed : HwBytes} :
    keygenKyberSeed? coins n kid = some seed ↔
      (kid = 1#32 ∧ seed = keygenLrKyberSeed coins) ∨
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
    bobPqskTerm? ks kid = some t ↔
      (kid = 1#32 ∧ t = randTerm 16 64) ∨
      (2 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1 ∧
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

private theorem keygenOpkSec?_eq_some_iff {coins : HwBytes} {n : Nat} {opkId : BitVec 32}
    {sk : HwBytes} :
    keygenOpkSec? coins n opkId = some sk ↔
      1 ≤ opkId.toNat ∧ opkId.toNat ≤ n ∧ sk = keygenOpkSec coins (opkId.toNat - 1) := by
  unfold keygenOpkSec?
  by_cases h : 1 ≤ opkId.toNat ∧ opkId.toNat ≤ n
  · simp [h, eq_comm]
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨hge, hle, _⟩
    exact h ⟨hge, hle⟩

private theorem bobOpkTerm?_eq_some_iff {ks : KeygenSetup} {opkId : BitVec 32} {t : DY.Bytes} :
    bobOpkTerm? ks opkId = some t ↔
      1 ≤ opkId.toNat ∧ opkId.toNat ≤ ks.nB ∧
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
  · exact List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨kid.toNat - 2, List.mem_range.mpr (by omega), rfl⟩)

private theorem keygenOpkSec?_mem_keygenCoins32 {ks : KeygenSetup} {opkId : BitVec 32}
    {sk : HwBytes} (h : keygenOpkSec? ks.coinsB ks.nB opkId = some sk) :
    sk ∈ keygenCoins32 ks := by
  unfold keygenCoins32 partyCoins32
  rw [List.mem_append]
  right
  rw [List.mem_append]
  right
  rw [keygenOpkSec?_eq_some_iff] at h
  rcases h with ⟨hge, hle, rfl⟩
  exact List.mem_map.mpr ⟨opkId.toNat - 1, List.mem_range.mpr (by omega), rfl⟩

private theorem ks_fresh_ikA (ks : KeygenSetup) : ks.fresh 0 32 = keygenIkSec ks.coinsA := rfl
private theorem ks_fresh_ikB (ks : KeygenSetup) : ks.fresh 5 32 = keygenIkSec ks.coinsB := rfl
private theorem ks_fresh_spkB (ks : KeygenSetup) : ks.fresh 10 32 = keygenSpkSec ks.coinsB := rfl
private theorem ks_fresh_lrKyberB (ks : KeygenSetup) :
    ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB := rfl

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
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2}
    (h : (tr.at? i : Option E2) = some e2) :
    ((tr.append e1).at? i : Option E2) = some e2 := by
  have hi : i < tr.length := by
    by_contra hge
    simp [Trace.at?, hge] at h
  rw [at?_append_of_lt tr e1 hi]
  exact h

private theorem trace_at?_of_le {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} {e : E} (h : (tr₁.at? i : Option E) = some e) :
    (tr₂.at? i : Option E) = some e := by
  have h' := Trace.at?_le (EntryT := E) tr₁ tr₂ i hle
  rwa [h] at h'

private abbrev TraceExtends (tr tr' : ExecTrace) : Prop := tr ≤ tr'

private theorem traceExtends_refl (tr : ExecTrace) : TraceExtends tr tr := Trace.le_refl tr

private theorem traceExtends_trans {a b c : ExecTrace} (h1 : TraceExtends a b)
    (h2 : TraceExtends b c) : TraceExtends a c := Trace.le_trans a b c h1 h2

private theorem traceExtends_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    TraceExtends tr (tr.append e) := by
  rw [DY.Trace.append_eq_1]
  exact Trace.le.extend tr tr _ (Trace.le_refl tr)

private theorem setupTr1_at?_0 (a : Participant) :
    (setupTr1 a).at? 0 = some (RndE 32) := by
  unfold setupTr1
  exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by simp [DY.Trace.length_eq_1])))))

private theorem setupTr1_at?_1 (a : Participant) :
    (setupTr1 a).at? 1 =
      some (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
        (DY.Signature.vk (randTerm 0 32)) true)) := by
  unfold setupTr1
  exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]))))

private theorem setupTr1_at?_2 (a : Participant) :
    (setupTr1 a).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) := by
  unfold setupTr1
  exact at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))

private theorem setupTr1_at?_4 (a : Participant) :
    (setupTr1 a).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr1
  exact at?_append_eq _ _ (by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

private theorem setupTr2_le_step {a b : Participant} :
    TraceExtends (setupTr1 a) (setupTr2 a b) := by
  unfold setupTr2
  exact traceExtends_trans (traceExtends_append _ _)
    (traceExtends_trans (traceExtends_append _ _)
    (traceExtends_trans (traceExtends_append _ _)
    (traceExtends_trans (traceExtends_append _ _) (traceExtends_append _ _))))

private theorem setupTr2_len (a b : Participant) : (setupTr2 a b).length = 10 := by
  unfold setupTr2 setupTr1
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]

private theorem setupTr2_at?_5 (a b : Participant) :
    (setupTr2 a b).at? 5 = some (RndE 32) := by
  unfold setupTr2
  exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by
      unfold setupTr1
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))))

private theorem setupTr2_at?_6 (a b : Participant) :
    (setupTr2 a b).at? 6 =
      some (EvE (.IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32))
        (DY.Signature.vk (randTerm 5 32)) true)) := by
  unfold setupTr2
  exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by
      unfold setupTr1
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]))))

private theorem setupTr2_at?_7 (a b : Participant) :
    (setupTr2 a b).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) := by
  unfold setupTr2
  exact at?_append_of_some _ (at?_append_of_some _
    (at?_append_eq _ _ (by
      unfold setupTr1
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))

private theorem runs_genSignedPrekey_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genSignedPrekey p hId) tr (tr.length + 3) tr' ∧
      TraceExtends tr tr' ∧
      tr'.length = tr.length + 6 ∧
      tr'.at? tr.length = some (RndE 32) ∧
      tr'.at? (tr.length + 1) = some (RndE 64) ∧
      tr'.at? (tr.length + 3) =
        some (StE p { kind := .signedPrekey, sk := randTerm tr.length 32 }) := by
  let spk := randTerm tr.length 32
  let nonce := randTerm (tr.length + 1) 64
  let tr' :=
    ((((((tr.append (RndE 32)).append (RndE 64)).append
      (EvE (.SignedPrekeyPublished p (DY.DiffieHellman.dhPk spk)))).append
      (StE p { kind := .signedPrekey, sk := spk })).append
      (NetE (DY.DiffieHellman.dhPk spk))).append
      (NetE (DY.Signature.sign sk nonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spk)))))
  refine ⟨tr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genSignedPrekey
    have hlen1 : (tr.append (RndE 32)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    refine Runs.bind (Runs.getKey hst) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    rw [hlen1]
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _) (traceExtends_append _ _)))))
  · simp [tr', DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl)))))
  · exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])))))
  · exact at?_append_of_some _ (at?_append_of_some _
      (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])))

private theorem runs_genPQPrekey_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genPQPrekey p hId) tr (tr.length + 3) tr' ∧
      TraceExtends tr tr' ∧
      tr'.length = tr.length + 6 ∧
      tr'.at? tr.length = some (RndE 64) ∧
      tr'.at? (tr.length + 1) = some (RndE 64) ∧
      tr'.at? (tr.length + 3) = some (StE p { kind := .pqPrekey, sk := randTerm tr.length 64 }) ∧
      tr'.at? (tr.length + 4) = some (NetE (DY.PQKem.kemPk (randTerm tr.length 64))) := by
  let pqsk := randTerm tr.length 64
  let nonce := randTerm (tr.length + 1) 64
  let tr' :=
    ((((((tr.append (RndE 64)).append (RndE 64)).append
      (EvE (.PQPrekeyPublished p (DY.PQKem.kemPk pqsk)))).append
      (StE p { kind := .pqPrekey, sk := pqsk })).append
      (NetE (DY.PQKem.kemPk pqsk))).append
      (NetE (DY.Signature.sign sk nonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqsk)))))
  refine ⟨tr', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genPQPrekey
    have hlen1 : (tr.append (RndE 64)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    refine Runs.bind (Runs.getKey hst) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    rw [hlen1]
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _) (traceExtends_append _ _)))))
  · simp [tr', DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl)))))
  · exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])))))
  · exact at?_append_of_some _ (at?_append_of_some _
      (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])))
  · exact at?_append_of_some _
      (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))

private theorem runs_genOneTimePrekey_full (tr : ExecTrace) (p : Participant) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genOneTimePrekey p) tr (tr.length + 2) tr' ∧
      TraceExtends tr tr' ∧
      tr'.length = tr.length + 4 ∧
      tr'.at? tr.length = some (RndE 32) ∧
      tr'.at? (tr.length + 2) =
        some (StE p { kind := .oneTimePrekey, sk := randTerm tr.length 32 }) := by
  let opk := randTerm tr.length 32
  let tr' :=
    ((((tr.append (RndE 32)).append
      (EvE (.OneTimePrekeyPublished p (DY.DiffieHellman.dhPk opk)))).append
      (StE p { kind := .oneTimePrekey, sk := opk })).append
      (NetE (DY.DiffieHellman.dhPk opk)))
  refine ⟨tr', ?_, ?_, ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.genOneTimePrekey
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.storeLocalState _ _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    convert Runs.pure _ _ using 2
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _)
      (traceExtends_trans (traceExtends_append _ _) (traceExtends_append _ _)))
  · simp [tr', DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl)))
  · exact at?_append_of_some _
      (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))

private theorem runs_genPrekeyPairs_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∀ n : Nat, ∃ tr', Runs (genPrekeyPairs p hId n) tr () tr' ∧
      TraceExtends tr tr' ∧
      tr'.length = tr.length + 10 * n ∧
      (∀ idx, idx < n →
        tr'.at? (tr.length + 10 * idx) = some (RndE 32) ∧
        tr'.at? (tr.length + 10 * idx + 2) =
          some (StE p { kind := .oneTimePrekey, sk := randTerm (tr.length + 10 * idx) 32 }) ∧
        tr'.at? (tr.length + 10 * idx + 4) = some (RndE 64) ∧
        tr'.at? (tr.length + 10 * idx + 7) =
          some (StE p { kind := .pqPrekey, sk := randTerm (tr.length + 10 * idx + 4) 64 }) ∧
        tr'.at? (tr.length + 10 * idx + 8) =
          some (NetE (DY.PQKem.kemPk (randTerm (tr.length + 10 * idx + 4) 64))))
  | 0 => ⟨tr, Runs.pure () tr, traceExtends_refl tr, by omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨tr1, hr1, he1, hlen1, hent1⟩ := runs_genPrekeyPairs_full hst n
    obtain ⟨tr2, hr2, he2, hlen2, hrnd_opk, hst_opk⟩ := runs_genOneTimePrekey_full tr1 p
    have hst2 : tr2.at? hId = some (StE p { kind := .identity, sk }) :=
      trace_at?_of_le (traceExtends_trans he1 he2) hst
    obtain ⟨tr3, hr3, he3, hlen3, hrnd_pq, _, hst_pq, hnet_pq⟩ := runs_genPQPrekey_full hst2
    refine ⟨tr3, ?_, traceExtends_trans he1 (traceExtends_trans he2 he3), by omega, ?_⟩
    · unfold genPrekeyPairs
      exact Runs.bind hr1 (Runs.bind hr2 (Runs.bind hr3 (Runs.pure () tr3)))
    · intro idx hidx
      by_cases hlt : idx < n
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hent1 idx hlt
        have he23 := traceExtends_trans he2 he3
        exact ⟨trace_at?_of_le he23 h1, trace_at?_of_le he23 h2,
               trace_at?_of_le he23 h3, trace_at?_of_le he23 h4, trace_at?_of_le he23 h5⟩
      · have hidx_eq : idx = n := by omega
        subst hidx_eq
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have := trace_at?_of_le he3 hrnd_opk
          rwa [hlen1] at this
        · have := trace_at?_of_le he3 hst_opk
          rwa [hlen1] at this
        · have h4 : tr2.length = tr.length + 10 * idx + 4 := by omega
          rwa [h4] at hrnd_pq
        · have h7 : tr2.length + 3 = tr.length + 10 * idx + 7 := by omega
          have h4 : tr2.length = tr.length + 10 * idx + 4 := by omega
          rw [h7, h4] at hst_pq
          exact hst_pq
        · have h8 : tr2.length + 4 = tr.length + 10 * idx + 8 := by omega
          have h4 : tr2.length = tr.length + 10 * idx + 4 := by omega
          rw [h8, h4] at hnet_pq
          exact hnet_pq

/-- Complete Bob entry, pubkey-network, and random-draw layout of `setupTraceN ks` for
arbitrary `0 ≤ nA, nB ≤ 100`. -/
private theorem setupTraceN_bob_layout (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (setupTraceN ks).at? 0 = some (RndE 32) ∧
    (setupTraceN ks).at? 1 =
      some (EvE (.IdentityRegistered ks.alice (DY.DiffieHellman.dhPk (randTerm 0 32))
        (DY.Signature.vk (randTerm 0 32)) true)) ∧
    (setupTraceN ks).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) ∧
    (setupTraceN ks).at? 5 = some (RndE 32) ∧
    (setupTraceN ks).at? 6 =
      some (EvE (.IdentityRegistered ks.bob (DY.DiffieHellman.dhPk (randTerm 5 32))
        (DY.Signature.vk (randTerm 5 32)) true)) ∧
    (setupTraceN ks).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) ∧
    (setupTraceN ks).at? 9 = some (StE ks.bob { kind := .identity, sk := randTerm 5 32 }) ∧
    (setupTraceN ks).at? 10 = some (RndE 32) ∧
    (setupTraceN ks).at? 13 = some (StE ks.bob { kind := .signedPrekey, sk := randTerm 10 32 }) ∧
    (setupTraceN ks).at? 16 = some (RndE 64) ∧
    (setupTraceN ks).at? 19 = some (StE ks.bob { kind := .pqPrekey, sk := randTerm 16 64 }) ∧
    (setupTraceN ks).at? 20 = some (NetE (DY.PQKem.kemPk (randTerm 16 64))) ∧
    (∀ idx, idx < ks.nB →
      (setupTraceN ks).at? (22 + 10 * idx) = some (RndE 32) ∧
      (setupTraceN ks).at? (24 + 10 * idx) =
        some (StE ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * idx) 32 }) ∧
      (setupTraceN ks).at? (26 + 10 * idx) = some (RndE 64) ∧
      (setupTraceN ks).at? (29 + 10 * idx) =
        some (StE ks.bob { kind := .pqPrekey, sk := randTerm (26 + 10 * idx) 64 }) ∧
      (setupTraceN ks).at? (30 + 10 * idx) =
        some (NetE (DY.PQKem.kemPk (randTerm (26 + 10 * idx) 64)))) := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hrA := runs_registerIdentity_a ks.alice
  have hrB := runs_registerIdentity_b hNe
  have hst4_2 : (setupTr2 ks.alice ks.bob).at? 4 =
      some (StE ks.alice { kind := .identity, sk := randTerm 0 32 }) :=
    trace_at?_of_le setupTr2_le_step (setupTr1_at?_4 ks.alice)
  have hst9_2 := setupTr2_at?_9 ks.alice ks.bob
  obtain ⟨tr3, hr3, he3, hlen3, hrnd10, _, hst13⟩ := runs_genSignedPrekey_full hst9_2
  obtain ⟨tr4, hr4, he4, hlen4, hrnd16, _, hst19, hnet20⟩ :=
    runs_genPQPrekey_full (trace_at?_of_le he3 hst9_2)
  obtain ⟨tr5, hr5, he5, _, hent5⟩ :=
    runs_genPrekeyPairs_full (trace_at?_of_le (traceExtends_trans he3 he4) hst9_2) ks.nB
  have hst4_5 := trace_at?_of_le (traceExtends_trans he3 (traceExtends_trans he4 he5)) hst4_2
  obtain ⟨tr6, hr6, he6, _, _, _, _⟩ := runs_genSignedPrekey_full hst4_5
  obtain ⟨tr7, hr7, he7, _, _, _, _, _⟩ := runs_genPQPrekey_full (trace_at?_of_le he6 hst4_5)
  obtain ⟨tr8, hr8, he8, _, _⟩ :=
    runs_genPrekeyPairs_full (trace_at?_of_le (traceExtends_trans he6 he7) hst4_5) ks.nA
  have hrun : Runs (setupActN ks.alice ks.bob ks.nA ks.nB) Trace.nil () tr8 := by
    unfold setupActN
    exact Runs.bind hrA (Runs.bind hrB (Runs.bind hr3 (Runs.bind hr4
      (Runs.bind hr5 (Runs.bind hr6 (Runs.bind hr7 hr8))))))
  have htr : setupTraceN ks = tr8 := hrun.2
  rw [htr]
  have he58 := traceExtends_trans he6 (traceExtends_trans he7 he8)
  have he48 := traceExtends_trans he5 he58
  have he38 := traceExtends_trans he4 he48
  have he28 := traceExtends_trans he3 he38
  have he18 := traceExtends_trans setupTr2_le_step he28
  have hlen2 : (setupTr2 ks.alice ks.bob).length = 10 := setupTr2_len ks.alice ks.bob
  have hlen3' : tr3.length = 16 := by omega
  have hlen4' : tr4.length = 22 := by omega
  rw [hlen2] at hrnd10 hst13
  rw [hlen3'] at hrnd16 hst19 hnet20
  rw [hlen4'] at hent5
  refine ⟨trace_at?_of_le he18 (setupTr1_at?_0 ks.alice),
    trace_at?_of_le he18 (setupTr1_at?_1 ks.alice),
    trace_at?_of_le he18 (setupTr1_at?_2 ks.alice),
    trace_at?_of_le he28 (setupTr2_at?_5 ks.alice ks.bob),
    trace_at?_of_le he28 (setupTr2_at?_6 ks.alice ks.bob),
    trace_at?_of_le he28 (setupTr2_at?_7 ks.alice ks.bob),
    trace_at?_of_le he28 hst9_2,
    trace_at?_of_le he38 hrnd10,
    trace_at?_of_le he38 hst13,
    trace_at?_of_le he48 hrnd16,
    trace_at?_of_le he48 hst19,
    trace_at?_of_le he48 hnet20,
    fun idx hidx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hent5 idx hidx
  refine ⟨trace_at?_of_le he58 h1, ?_, ?_, ?_, ?_⟩
  · have := trace_at?_of_le he58 h2
    rwa [show 22 + 10 * idx + 2 = 24 + 10 * idx by omega] at this
  · have := trace_at?_of_le he58 h3
    rwa [show 22 + 10 * idx + 4 = 26 + 10 * idx by omega] at this
  · have := trace_at?_of_le he58 h4
    rw [show 22 + 10 * idx + 7 = 29 + 10 * idx by omega,
        show 22 + 10 * idx + 4 = 26 + 10 * idx by omega] at this
    exact this
  · have := trace_at?_of_le he58 h5
    rw [show 22 + 10 * idx + 8 = 30 + 10 * idx by omega,
        show 22 + 10 * idx + 4 = 26 + 10 * idx by omega] at this
    exact this

private theorem mem_setupRandomsAtN_of_at? (ks : KeygenSetup) {i n : Nat}
    (hat : (setupTraceN ks).at? i = some (RndE n)) :
    (i, n) ∈ setupRandomsAtN ks := by
  have hi : i < (setupTraceN ks).length := by
    by_contra hge
    simp [Trace.at?, hge] at hat
  unfold setupRandomsAtN newIndices
  rw [List.mem_filterMap]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_range']
    refine ⟨i, ?_, by simp [Trace.length_eq_1]⟩
    simpa [Trace.length_eq_1] using hi
  · rw [hat]
    rfl

theorem setupRandomsAtN_bob_mem (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (0, 32) ∈ setupRandomsAtN ks ∧
    (5, 32) ∈ setupRandomsAtN ks ∧
    (10, 32) ∈ setupRandomsAtN ks ∧
    (16, 64) ∈ setupRandomsAtN ks ∧
    (∀ idx, idx < ks.nB →
      (22 + 10 * idx, 32) ∈ setupRandomsAtN ks ∧
      (26 + 10 * idx, 64) ∈ setupRandomsAtN ks) := by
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
    {opkId : Option (BitVec 32)} {opk : Option DY.Bytes}
    (hopk : (opkId = none ∧ opk = none) ∨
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
  have hst_pq : tr.at? (bobKeyHandlesOf kpkId opkId).pqspk =
      some (StE ks.bob { kind := .pqPrekey, sk := pqsk }) := by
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
  simp only [DY.Libsignal.Composed.Refinement.concretizeRandom, hn, ↓reduceIte,
    DY.Libsignal.Composed.Refinement.node]
  exact hsetup.1 (ts, n) hmem

theorem gamma_bobPqskTerm?_eq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed : HwBytes}
    (hterm : bobPqskTerm? ks kid = some pqskTerm)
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
    · rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 _ (by omega)).2,
        ks_fresh_otKyberB ks (by omega)]

theorem gamma_bobOpkTerm?_eq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {opkId : BitVec 32} {opkTerm : DY.Bytes} {sk : HwBytes}
    (hterm : bobOpkTerm? ks opkId = some opkTerm)
    (hsk : keygenOpkSec? ks.coinsB ks.nB opkId = some sk) :
    gamma interp S g opkTerm = sk := by
  have hmems := setupRandomsAtN_bob_mem ks hwf
  rw [bobOpkTerm?_eq_some_iff] at hterm
  rw [keygenOpkSec?_eq_some_iff] at hsk
  rcases hterm with ⟨hge, hle, rfl⟩
  rcases hsk with ⟨_, _, rfl⟩
  rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 _ (by omega)).1,
    ks_fresh_opkB ks (by omega)]

/-- Multi-key generalization of `IC13_Stage1Kyber.gamma_bobKemShare` across all `1 + ks.nB` Bob
Kyber pre-keys (`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time). -/
theorem gamma_bobKemShareN {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : PreKeyFields} {x : PreKeyRepKg} {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed : HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g p x)
    (hkid : p.kyberPreKeyId = some kid)
    (hterm : bobPqskTerm? ks kid = some pqskTerm)
    (hseed : keygenKyberSeed? ks.coinsB ks.nB kid = some seed)
    (hct_p : p.kyberCiphertext = some (kyberKey (gamma interp S g x.ct)))
    (hct_len : (gamma interp S g x.ct).length = 1568) :
    gamma interp S g
      ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD (DY.PQKem.kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol
        [(kyber1024KeyPair seed).2, gamma interp S g x.ct]).getD [] := by
  have hseed_mem : seed ∈ allKeygenKemSeeds ks := keygenKyberSeed?_mem_allKeygenKemSeeds hseed
  have hg_pqsk : gamma interp S g pqskTerm = seed :=
    gamma_bobPqskTerm?_eq hwf hsetup hterm hseed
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
    have hct_gamma :
        (if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol
            [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).take 1568
         else []) = gamma interp S g x.ct := by
      conv_rhs => rw [hct_eq, gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss =
        if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol
            [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).drop 1568
        else [] := by
      rw [hss_eq, gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_cases h32 : (gamma interp S g eTerm).length = 32
      · exact h32
      · simp only [h32, ↓reduceIte] at hct_gamma
        rw [← hct_gamma] at hct_len
        simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    have henc :
        (interp kyberEncapsSymbol
          [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).map
          (fun out => (out.take 1568, out.drop 1568)) =
        some (gamma interp S g x.ct, gamma interp S g ss) := by
      cases hout : interp kyberEncapsSymbol
          [(kyber1024KeyPair seed).1, gamma interp S g eTerm] with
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
    have hdec_eq : interp kyberDecapsSymbol
        [(kyber1024KeyPair seed).2, gamma interp S g x.ct] =
        some (gamma interp S g ss) := by
      refine Classical.byContradiction fun hne => hnkm ?_
      exact ⟨kid, pqskTerm, seed, eTerm, gamma interp S g x.ct, gamma interp S g ss,
        hkid, hterm, hseed, hct_eq, he_len, hct_p, henc, hne⟩
    rw [hdec_eq]

theorem kyberMismatchOnKeygen_congr_ct {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x y : PreKeyRepKg}
    (h : x.ct = y.ct) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g p x ↔
      KyberMismatchOnKeygen interp kemKeyGen ks S g p y := by
  unfold KyberMismatchOnKeygen
  rw [h]

@[expose] def bobOpkKg? (ks : KeygenSetup) (p : PreKeyFields) : Option (Option DY.Bytes) :=
  match p.preKeyId with
  | none => some none
  | some id => (bobOpkTerm? ks id).map some

@[expose] def bobPqskKg? (ks : KeygenSetup) (p : PreKeyFields) : Option DY.Bytes :=
  p.kyberPreKeyId.bind (bobPqskTerm? ks)

@[expose] def bobTrialGuardKg (ks : KeygenSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRepKg) (msg : TRSignalMsg) (opk : Option DY.Bytes) : Bool :=
  let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
  let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
  decide (DY.X25519.leValue ekBytes < DY.X25519.p25519) &&
    !DY.X25519.isLowOrderKey ekBytes &&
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
  pqxdhKdf (pqxdhIkm (agree ikA spk) (agree x.ek ikB) (agree x.ek spk)
    (opk.map (agree x.ek ·)) ss)

@[expose] def bobInitChainKg (keys : HandshakeKeys) (msg : TRSignalMsg) : RecvChain :=
  { ratchetKey := msg.ratchetKey,
    chainKey := (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2,
    index := 0, rIdx := 2 }

theorem bobTrialsKeygen_some_some {ks : KeygenSetup} {tr : ExecTrace} {p : PreKeyFields}
    {x : PreKeyRepKg} {msg : TRSignalMsg}
    {opk : Option DY.Bytes} {pqsk seed : DY.Bytes} {c' : RecvChain}
    (hopk : bobOpkKg? ks p = some opk)
    (hpq : bobPqskKg? ks p = some pqsk)
    (hguard : bobTrialGuardKg ks tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqsk opk x) msg) msg.counter =
      some (seed, c')) :
    let keys := bobHandshakeKeysKg pqsk opk x
    let c := bobInitChainKg keys msg
    let own := ((DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
      msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
    bobTrialsKeygen ks tr p x msg =
      [{ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)),
         myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)),
         extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++
           skippedSeeds c msg.counter,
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
          let own := ((DY.Spqr.spqrRecv
            (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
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
    {opk : Option DY.Bytes} {pqsk seed salt : DY.Bytes} {c' : RecvChain}
    (hopk : bobOpkKg? ks p = some opk)
    (hpq : bobPqskKg? ks p = some pqsk)
    (hguard : bobTrialGuardKg ks tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqsk opk x) msg) msg.counter =
      some (seed, c'))
    (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∈
      (bobTrialsKeygen ks tr p x msg).flatMap (trialTermsKg salts msg) := by
  rw [bobTrialsKeygen_some_some hopk hpq hguard hcmk]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg, List.mem_append,
    List.mem_flatMap]
  right
  exact ⟨salt, hsalt, by simp⟩

theorem bytesMatchEntryKeygen_leakPq_false_clamped
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) (b : HwBytes) (anchor : Option Nat)
    (hb : b = gamma interp S g t ∨ b = clamp (gamma interp S g t)) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g .leak b ⟨.leak, [t], .leakPq false, anchor⟩ :=
  ⟨rfl, t, rfl, hb⟩

theorem bytesMatchEntryKeygen_leakPq_true_kyber
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) (anchor : Option Nat) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g .leak
      (kyberKey (kemKeyGen (gamma interp S g t)).2) ⟨.leak, [t], .leakPq true, anchor⟩ :=
  ⟨rfl, t, rfl, rfl⟩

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
  oneTime_entries :
    ∀ k, k < ks.nB →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len : st.kyberOneTime.length = ks.nB
  kyberOneTime_entries :
    ∀ k, k < ks.nB →
      st.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB k)
            (keygenOtKyberNonce ks.coinsB k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv :
    ∃ seen,
      st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
          (keygenLrKyberNonce ks.coinsB), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (∀ bk : HwBytes, bk ∈ accepted ↔
        ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)

/-- Project `PqPartyInvN.PartyInvN` at `ks.bob` onto `BobKeyStoreInvN`. -/
theorem BobKeyStoreInvN.of_partyInvN {interp : ExternInterpretation}
    {P : CryptoVerification.E2E.PEParams} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {accepted : List HwBytes} {st : PqParty} {d : DirectorySnapshot}
    (h : PartyInvN interp P ks accepted ks.bob st d) :
    BobKeyStoreInvN interp ks accepted st where
  me_eq := by have h1 := h.me_eq; rwa [coinsOfParty_bob hwf.1] at h1
  peerId_eq := by have h1 := h.peerId_eq; rwa [peerIkSecOf_bob hwf.1] at h1
  signed_eq := by have h1 := h.signed_eq; rwa [coinsOfParty_bob hwf.1] at h1
  oneTime_len := by have h1 := h.oneTime_len; rwa [coinsOfParty_bob hwf.1] at h1
  oneTime_entries := by have h1 := h.oneTime_entries; rwa [coinsOfParty_bob hwf.1] at h1
  kyberOneTime_len := by have h1 := h.kyberOneTime_len; rwa [coinsOfParty_bob hwf.1] at h1
  kyberOneTime_entries := by have h1 := h.kyberOneTime_entries; rwa [coinsOfParty_bob hwf.1] at h1
  kyberLastResort_inv := by
    have h1 := h.kyberLastResort_inv; rw [coinsOfParty_bob hwf.1] at h1
    rcases h1 with ⟨seen, hlr, hspk, hacc⟩
    exact ⟨seen, hlr, hspk, hacc rfl⟩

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
    {base n : Nat} (hlen : l.length = n)
    (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v))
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

private theorem djbKey_inj_kg {v w : List.Vector (BitVec 8) 32} (h : djbKey v = djbKey w) :
    v = w :=
  Subtype.ext (List.cons.inj h).2

private theorem preKeysNamedBy_of_bobKeyStore {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {st : PqParty}
    (h : BobKeyStoreInvN interp ks accepted st)
    {m : PreKeyMessageFields} {k : ResponderPreKeySecrets} (hk : preKeysNamedBy st m = some k) :
    m.spkId = 1#32 ∧ k.spkId = 1#32 ∧ k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB) ∧
    ((m.kpkId = 1#32 ∧ k.kpkId = 1#32 ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).sec) ∨
     (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ k.kpkId = BitVec.ofNat 32 (idx + 2) ∧
      st.kyberOneTime[idx]? =
        some (BitVec.ofNat 32 (idx + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
            (keygenOtKyberNonce ks.coinsB idx))) ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).sec)) ∧
    ((m.opkId = none ∧ k.opk = none) ∨
     (∃ idx, idx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (idx + 1)) ∧
      st.oneTime[idx]? =
        some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB idx))) ∧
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
      have hky_cases :
          (m.kpkId = 1#32 ∧
            kyber = expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
              (keygenLrKyberNonce ks.coinsB)) ∨
          (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧
            st.kyberOneTime[idx]? =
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
            obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 2)
              h.kyberOneTime_len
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
            obtain ⟨idx, hidx, hj_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 1)
              h.oneTime_len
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
    {ks : KeygenSetup} {accepted : List HwBytes} {st st1 : PqParty}
    (h : BobKeyStoreInvN interp ks accepted st)
    {m : PreKeyMessageFields} (hspk : m.spkId = 1#32) (hmk : markKyberUsed st m = some st1) :
    (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧
        st.kyberOneTime[idx]? =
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
      obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv_kg (base := 2)
        h.kyberOneTime_len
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
    (S : OpaqueSymbolSemantics) (stB : PqParty) (accepted : List HwBytes)
    (evs₁ : List CliEventKg) : Prop where
  lr_baseKeys_in_accepted :
    ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ ek ∈ bobDoneLrBaseKeysKg (runTraceN ks ss'), ecKey (gamma interp S g' ek) ∈ accepted
  ot_kyber_fresh_of_unused :
    ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ kidx, kidx < ks.nB →
        (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
        DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ∉ bobDonePqPksKg (runTraceN ks ss')
  opk_unused_of_present :
    ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ oidx, oidx < ks.nB →
        (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
        opkUsedB (runTraceN ks ss') ks.bob (DY.DiffieHellman.dhPk (randTerm (22 + 10 * oidx) 32)) =
          false

/-- Post-boot functional-correctness contract for a non-promote Bob pre-key `recv` call `c`
exiting with `(code, out)` against Bob's pre-key store `stB` (discharged in `SlotRecvNo` from
address-parametric `PostBootCliCorrectFor` + `pqRecvPrekeyModelFor` + `NoMatchSessionFilePureFor`). -/
structure BobPrekeyRecvContract (stB : PqParty) (c : CliCallKg) (code : Nat)
    (out : HwBytes) : Prop where
  exit_zero_model :
    code = 0 →
    ∃ (body : HwBytes) (q : PreKeyFields) (m : PreKeyMessageFields)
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
      SignalPqxdh.Model.acceptKeys
        (modelPrims X realPEParams) (acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
        q.inner .preKey (CryptoGames.HKDF.bytesToKey32 c.coins)
        (initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
          ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))) = (.ok out, st_dec) ∧
      markKyberUsed stB m = some st1

/-- Multi-key `FreshKyberPreKeyOnKg` witness derived from `BobKeyStoreInvN`, `markKyberUsed`, and
`BobRecvStepInvN` (dispatching `kpkId = 1` replay log vs `kpkId ∈ 2..=ks.nB+1` one-time slot). -/
theorem freshKyberPreKeyOnKg_of_bobKeyStore {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB st1 : PqParty} {m : PreKeyMessageFields} {q : PreKeyFields}
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (hstepInv : BobRecvStepInvN interp ks kb S stB accepted evs₁)
    (hspk : m.spkId = 1#32)
    (hkpk_q : q.kyberPreKeyId = some m.kpkId)
    (hbk_q : q.baseKey.take 33 = djbKey m.baseKey)
    (hmk : markKyberUsed stB m = some st1)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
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

/-- `PartyInvN`-specialized wrapper for `freshKyberPreKeyOnKg_of_bobKeyStore`. -/
theorem freshKyberPreKeyOnKg_of_partyInvN {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB st1 : PqParty} {d : DirectorySnapshot} {m : PreKeyMessageFields} {q : PreKeyFields}
    (hB : PartyInvN interp realPEParams ks accepted ks.bob stB d)
    (hstepInv : BobRecvStepInvN interp ks kb S stB accepted evs₁)
    (hspk : m.spkId = 1#32)
    (hkpk_q : q.kyberPreKeyId = some m.kpkId)
    (hbk_q : q.baseKey.take 33 = djbKey m.baseKey)
    (hmk : markKyberUsed stB m = some st1)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁) :
    FreshKyberPreKeyOnKg interp ks S g' (runTraceN ks ss') q :=
  freshKyberPreKeyOnKg_of_bobKeyStore hwf (BobKeyStoreInvN.of_partyInvN hwf hB)
    hstepInv hspk hkpk_q hbk_q hmk hex' hnrc'

private theorem matchesEventsAtKeygen_snoc_run0 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ev : RunEvent} (hrej : RunRejectedKg ev) :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (evs ++ [.run ev]) vis
  | _, _, _, _, _, _, .nil hinv => by
    simpa only [List.nil_append] using
      MatchesEventsAtKeygen.run0 (pre := []) (fun _ hx => by cases hx) hrej (.nil hinv)
  | _, _, _, _, _, _, .run1 hpre hrm hrest => by
    simpa only [List.cons_append] using
      MatchesEventsAtKeygen.run1 hpre hrm (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .run0 hpre hrej0 hrest => by
    simpa only [List.cons_append] using
      MatchesEventsAtKeygen.run0 hpre hrej0 (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .env hpre hem hrest => by
    simpa only [List.cons_append] using
      MatchesEventsAtKeygen.env hpre hem (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .clear hrest => by
    simpa only [List.cons_append] using
      MatchesEventsAtKeygen.clear (matchesEventsAtKeygen_snoc_run0 hrej hrest)

/-- Rejected CLI run (`RunRejectedKg ev`) extends `ExplainsKeygen` with unchanged `(g, ss, vis)`. -/
theorem explainsKeygen_snoc_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev)
    (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]) :=
  ⟨hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2.1, matchesEventsAtKeygen_snoc_run0 hrej hexp.2.2.2.2⟩

private theorem not_readCollisionKeygen_snoc_rejected
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev]) := by
  rintro ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out, heq, hss, hcmd, hexit, hme, hcol⟩
  cases hrev : evs₂.reverse with
  | nil =>
    have hnil : evs₂ = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have hlast := List.append_inj_right' heq rfl
    injection hlast with hev_run
    injection hev_run with hev_eq
    subst hev_eq
    exact hrej out hexit
  | cons last init_rev =>
    have hevs2_eq : evs₂ = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hevs2_eq] at heq
    have heq' : evs ++ [.run ev] = (evs₁ ++ .run ev₀ :: init_rev.reverse) ++ [last] := by
      simpa [List.append_assoc] using heq
    have hpre := List.append_inj_left' heq' rfl
    exact hnrc ⟨evs₁, ev₀, init_rev.reverse, ss₁, ss₂, m, vis₁, out, hpre, hss, hcmd, hexit, hme, hcol⟩

/-! ## 4. Multi-Key Binary-to-Crypto Contract, `gamma` Agreement, and Representation Non-Emptiness -/

private theorem toByteVec_toList_of_len {n : Nat} {b : HwBytes} (h : b.length = n) :
    (CryptoGames.MLKEM.toByteVec n b).toList = b := by
  apply List.ext_getElem
  · rw [List.Vector.toList_length, h]
  · intro i _ hi₂
    simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      Option.getD_some]

private theorem toByteVec_eq_bytesToVec_of_len {n : Nat} {b : HwBytes} (h : b.length = n) :
    CryptoGames.MLKEM.toByteVec n b = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec n b := by
  apply List.Vector.eq
  rw [toByteVec_toList_of_len h]
  unfold Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec
  change b = (b ++ List.replicate n 0#8).take n
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

private theorem kyber1024KeyPair_snd_len (seed : HwBytes) :
    (kyber1024KeyPair seed).2.length = 3168 := by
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

private theorem syntheticSetupKg_secretBytes (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kseed : HwBytes) (opkSec? : Option HwBytes) :
    let r := syntheticSetupKg ks kseed opkSec?
    DY.Libsignal.Composed.Refinement.secretBytes r 0 = keygenIkSec ks.coinsA ∧
    DY.Libsignal.Composed.Refinement.secretBytes r 1 = keygenIkSec ks.coinsB ∧
    DY.Libsignal.Composed.Refinement.secretBytes r 2 = keygenSpkSec ks.coinsB ∧
    (∀ sk, opkSec? = some sk → DY.Libsignal.Composed.Refinement.secretBytes r 6 = sk) := by
  have hs := Symbolic.Swarm.CREF.TR.secretBytes_eq (syntheticSetupKg ks kseed opkSec?) hwf.1
  refine ⟨?_, ?_, ?_, fun sk hsk => ?_⟩
  · rw [hs.1]; rfl
  · rw [hs.2.1]; rfl
  · rw [hs.2.2.1]; rfl
  · have hw : (syntheticSetupKg ks kseed opkSec?).withOpk = true := by simp [syntheticSetupKg, hsk]
    rw [hs.2.2.2.2 hw]; simp [syntheticSetupKg, hsk]

private theorem syntheticSetupKg_kyberDecapsBytes (interp : ExternInterpretation)
    (ks : KeygenSetup) (kseed : HwBytes) (opkSec? : Option HwBytes) (ct : HwBytes) :
    DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp (syntheticSetupKg ks kseed opkSec?) ct =
      interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct] := by
  rfl

private theorem modelAgree_realPEParams_of_realPrimsMatchKg {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams :=
  hmatch

private theorem externContractsHoldCli_of_keygen {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) :
    DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp :=
  hcontracts

private theorem realSpqrChainKeyKg_eq_spqrChainKeyOf {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    (realOpaqueSem interp).chainKey =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf (interpOfParams interp realPEParams) := by
  unfold Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf
  rw [sha256CompressFunction_interpOfParams]
  have hF : CryptoVerification.SignalSession.realCrypto.F =
      DY.Libsignal.Refinement.sha256CompressFunction interp := hmatch.1
  change Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB CryptoVerification.SignalSession.realCrypto.F =
    Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB
      (DY.Libsignal.Refinement.sha256CompressFunction interp)
  rw [hF]

private theorem rpkKg_acceptKeys_baseKey_ok
    {interp : ExternInterpretation} {X : UnreachedPqxdhPrimitives}
    (hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams)
    (hExt : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp)
    {ikBsk : HwBytes} (hikB_len : ikBsk.length = 32)
    {me : CryptoVerification.E2E.LocalIdentity} {k : ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {q : PreKeyFields}
    (hid : me.idPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 ikBsk)
    (hbk_take : q.baseKey.take 33 = djbKey m.baseKey)
    (hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams)
      (acceptInput realPEParams me k m) = some dk) :
    ((q.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((q.baseKey.take 33).drop 1) := by
  obtain ⟨hcanon, hdh2_ne⟩ := rpkNew_acceptKeys_some_guards hacc
  rw [hbk_take]
  dsimp only [djbKey, List.drop]
  obtain ⟨hlt, htf⟩ := isCanonical_modelPrims_inv hAgree X m.baseKey hcanon
  have hdh2_eq :
      ofU8 ((modelPrims X realPEParams).x25519
        (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp ikBsk m.baseKey.toList := by
    change ofU8 ((modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C me.idPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hid]
    exact x25519_modelPrims_keyPairOf_bytesToVec hAgree X hikB_len m.baseKey
  have hclamp_len : (clamp ikBsk).length = 32 := by rw [clamp_length, hikB_len]
  have hlow : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat) = false := by
    cases hl : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat)
    · rfl
    · exfalso
      have hz := (hExt.1.x25519_agreement_zero_iff_low_order
        (clamp ikBsk) m.baseKey.toList hclamp_len m.baseKey.toList_length).mpr hl
      have hdh2_zero :
          ofU8 ((modelPrims X realPEParams).x25519
            (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
          List.replicate 32 0#8 := by
        rw [hdh2_eq]
        simpa [Symbolic.Swarm.CREF.TR.dhAgreeBytes] using hz
      have hdh2_u8 :
          (modelPrims X realPEParams).x25519
            (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk =
          List.replicate 32 0 := by
        have h := congrArg CryptoVerification.E2E.toU8 hdh2_zero
        rw [toU8_ofU8_id] at h
        simpa [CryptoVerification.E2E.toU8] using h
      exact hdh2_ne hdh2_u8
  exact ⟨m.baseKey.toList_length, hlt, hlow, htf⟩

private theorem rpkKg_kemDecaps_modelPrims {interp : ExternInterpretation}
    (hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams)
    (X : UnreachedPqxdhPrimitives) (kseed : HwBytes) (ct : List.Vector (BitVec 8) 1568) :
    ((modelPrims X realPEParams).kemDecaps
      (CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2))
      (CryptoVerification.E2E.vecU8 ct)).map ofU8 =
    some ((interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct.toList]).getD []) := by
  let kpkSec := CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2
  have hctLen : ((CryptoVerification.E2E.vecU8 ct).length == SignalPqxdh.kyberCtLen) = true := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, SignalPqxdh.kyberCtLen]
  change (if (CryptoVerification.E2E.vecU8 ct).length == SignalPqxdh.kyberCtLen then
    some (CryptoVerification.E2E.vecU8 (realPEParams.Q.decaps
      (CryptoVerification.E2E.u8Vec 3168 (CryptoVerification.E2E.vecU8 kpkSec))
      (CryptoVerification.E2E.u8Vec SignalPqxdh.kyberCtLen (CryptoVerification.E2E.vecU8 ct))))
    else none).map ofU8 = _
  simp only [hctLen, ↓reduceIte]
  change (some (CryptoVerification.E2E.vecU8 (realPEParams.Q.decaps
    (CryptoVerification.E2E.u8Vec 3168 (CryptoVerification.E2E.vecU8 kpkSec))
    (CryptoVerification.E2E.u8Vec 1568 (CryptoVerification.E2E.vecU8 ct))))).map ofU8 = _
  have hu : ∀ {n : Nat} (v : List.Vector (BitVec 8) n),
      CryptoVerification.E2E.u8Vec n (CryptoVerification.E2E.vecU8 v) = v := fun v =>
    u8Vec_toU8_of_length v.2
  rw [hu kpkSec, hu ct, Option.map_some]
  have hof : ofU8 (CryptoVerification.E2E.vecU8 (realPEParams.Q.decaps kpkSec ct)) =
      (realPEParams.Q.decaps kpkSec ct).toList := ofU8_toU8_id _
  rw [hof]
  have hsec : kpkSec.toList = (kyber1024KeyPair kseed).2 :=
    toByteVec_toList_of_len (kyber1024KeyPair_snd_len kseed)
  have hk := hAgree.2.2.2.2.2.2 kpkSec ct
  rw [hsec] at hk
  rw [hk]; rfl

private theorem ourId_eq_of_idPriv_kg {interp : ExternInterpretation}
    (hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams)
    {ikBsk : HwBytes} (hikB_len : ikBsk.length = 32)
    {me : CryptoVerification.E2E.LocalIdentity}
    (hid : me.idPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 ikBsk) :
    (⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ : CryptoGames.LibsignalSession.IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp ikBsk).getD i.val 0#8)⟩⟩ := by
  rw [hid]
  have hec := ecKey_pubBytes_eq_djbKey_keyPairOf hAgree hikB_len
  have htl : (keyPairOf realPEParams.C
      (Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 ikBsk)).publicKey.bytes.toList =
      pubBytes interp ikBsk := (List.cons.inj hec.symm).2
  exact congrArg CryptoGames.LibsignalSession.IdentityKey.mk
    (congrArg CryptoGames.LibsignalSession.PublicKey.mk (vector_eq_ofFn_getD_of_toList_eq _ _ htl))

private structure RecvAcceptContractKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (stB : PqParty) (b pt : HwBytes) (q : PreKeyFields)
    (kpkId : BitVec 32) (pqskTerm : DY.Bytes) (kseed ct_wire : HwBytes)
    (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes) : Prop where
  parse_eq : DY.Libsignal.PQXDH.Refinement.parsePreKeyWire b = some q
  ver_eq : q.version = 4
  spk_eq : q.signedPreKeyId = 1#32
  id_eq : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  kpk_q : q.kyberPreKeyId = some kpkId
  kpk_range : 1 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1
  pqsk_eq : bobPqskTerm? ks kpkId = some pqskTerm
  kseed_eq : keygenKyberSeed? ks.coinsB ks.nB kpkId = some kseed
  ct_q : q.kyberCiphertext = some (kyberKey ct_wire)
  ct_len : ct_wire.length = 1568
  opk_cases :
    (q.preKeyId = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
    (∃ oidx, oidx < ks.nB ∧ q.preKeyId = some (BitVec.ofNat 32 (oidx + 1)) ∧
      opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
      opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
      stB.oneTime[oidx]? =
        some (BitVec.ofNat 32 (oidx + 1), some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx))))
  tryFrom_ok : SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner
  inner_ver : q.inner.messageVersion = BitVec.ofNat 8 DY.Libsignal.TripleRatchet.messageVersion.toNat
  ctr_le : q.inner.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps
  pqRatchet_ne : q.inner.pqRatchet ≠ []
  baseKey_ec : q.baseKey.take 33 = ecKey ((q.baseKey.take 33).drop 1)
  baseKey_ok :
    ((q.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((q.baseKey.take 33).drop 1)
  rk_not_low : DY.X25519.isLowOrderKey (q.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false
  mac_eq :
    Symbolic.Swarm.CREF.TR.bobExpectedMacBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire =
      q.message.drop (q.message.length - 8)
  dec_eq :
    interp DY.Libsignal.Refinement.aesCbcDecryptSymbol
      [q.inner.ciphertext,
       Symbolic.Swarm.CREF.TR.trCipherKeyBytes (DY.Libsignal.Refinement.sha256CompressFunction interp)
         (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2,
       (Symbolic.Swarm.CREF.TR.trIvBytes (DY.Libsignal.Refinement.sha256CompressFunction interp)
         (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2).take 16] =
      some pt

private theorem rpkKg_accept_contract_core
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields} {m : PreKeyMessageFields}
    {k : ResponderPreKeySecrets} {dk : SignalPqxdh.DRKey} {expected : Option HwBytes}
    {coins : BitVec 256} {st_dec : SessionState HwBytes} {X : UnreachedPqxdhPrimitives}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hparse_w : DY.Libsignal.PQXDH.Refinement.parsePreKeyWire b = some q)
    (hq_ver : q.version = 4)
    (hq_msg : m.inner = q.message)
    (hq_opk : q.preKeyId = m.opkId)
    (hq_spk : q.signedPreKeyId = m.spkId)
    (hq_kpk : q.kyberPreKeyId = some m.kpkId)
    (hq_ct : q.kyberCiphertext = some (kyberKey m.kyberCt.toList))
    (hq_bk : q.baseKey.take 33 = djbKey m.baseKey)
    (hq_ik : q.identityKey.take 33 = djbKey m.idPub)
    (htry : SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hme_id : stB.me.idPriv = CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsB))
    (hspk_id : m.spkId = 1#32)
    (hspk_priv : k.spkPriv = CryptoGames.MLKEM.toByteVec 32 (keygenSpkSec ks.coinsB))
    (hkpk_id : m.kpkId = kpkId)
    (hkpk_range : 1 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1)
    (hpqsk : bobPqskTerm? ks kpkId = some pqskTerm)
    (hkseed : keygenKyberSeed? ks.coinsB ks.nB kpkId = some kseed)
    (hk_kpkSec : k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2)
    (hopk_cases :
      (m.opkId = none ∧ k.opk = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
        stB.oneTime[oidx]? =
          some (BitVec.ofNat 32 (oidx + 1), some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)))))
    (hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams)
      (acceptInput realPEParams stB.me k m) = some dk)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
      q.inner .preKey coins
      (initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
        ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st_dec)) :
    RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed m.kyberCt.toList opkTerm? opkSec? := by
  let interp' := interpOfParams interp realPEParams
  let r := syntheticSetupKg ks kseed opkSec?
  have hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams :=
    modelAgree_realPEParams_of_realPrimsMatchKg hmatch
  have hAgree' : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp' realPEParams :=
    (modelAgree_interpOfParams interp realPEParams).mpr hAgree
  have hExt : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp :=
    externContractsHoldCli_of_keygen hcontracts
  have hExt' : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp' :=
    externContractsHoldCli_interpOfParams realPEParams hExt
  have hBridge' := rpkModelHookBridge_interpOfParams hAgree
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hikA_len : (keygenIkSec ks.coinsA).length = 32 := keygenIkSec_length hwf.2.2.2.2.1
  have hikB_len : (keygenIkSec ks.coinsB).length = 32 := keygenIkSec_length hwf.2.2.2.2.2
  have hspk_len : (keygenSpkSec ks.coinsB).length = 32 := keygenSpkSec_length hwf.2.2.2.2.2
  have hme_btv : stB.me.idPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 (keygenIkSec ks.coinsB) := by
    rw [hme_id]; exact toByteVec_eq_bytesToVec_of_len hikB_len
  have hspk_btv : k.spkPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 (keygenSpkSec ks.coinsB) := by
    rw [hspk_priv]; exact toByteVec_eq_bytesToVec_of_len hspk_len
  have hbase := rpkKg_acceptKeys_baseKey_ok hAgree' hExt' hikB_len hme_btv hq_bk hacc
  have hek_q : Symbolic.Swarm.CREF.TR.ekBytes q = m.baseKey.toList := by
    unfold Symbolic.Swarm.CREF.TR.ekBytes
    change (q.baseKey.drop 1).take (33 - 1) = m.baseKey.toList
    rw [← List.drop_take, hq_bk]; rfl
  have hdh1 :
      ofU8 ((modelPrims X realPEParams).x25519
        (acceptInput realPEParams stB.me k m).spkBSk (acceptInput realPEParams stB.me k m).hdr.ikAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 2)
        (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 0)) := by
    change ofU8 ((modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.idPub)) = _
    rw [hspk_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hspk_len m.idPub,
      hid_pub, hsec.2.2.1, hsec.1, pubBytes_interpOfParams]
  have hdh2 :
      ofU8 ((modelPrims X realPEParams).x25519
        (acceptInput realPEParams stB.me k m).ikBSk (acceptInput realPEParams stB.me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 1)
        (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C stB.me.idPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hme_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hikB_len m.baseKey,
      hek_q, hsec.2.1]
  have hdh3 :
      ofU8 ((modelPrims X realPEParams).x25519
        (acceptInput realPEParams stB.me k m).spkBSk (acceptInput realPEParams stB.me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 2)
        (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hspk_btv, x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hspk_len m.baseKey,
      hek_q, hsec.2.2.1]
  have hopk_inp :
      (q.preKeyId = none ∧ (acceptInput realPEParams stB.me k m).hdr.opkId? = none ∧
        (acceptInput realPEParams stB.me k m).opkBSk? = none) ∨
      (∃ id1 id2 opkSk, q.preKeyId = some id1 ∧
        (acceptInput realPEParams stB.me k m).hdr.opkId? = some id2 ∧
        (acceptInput realPEParams stB.me k m).opkBSk? = some opkSk ∧
        ofU8 ((modelPrims X realPEParams).x25519 opkSk
          (acceptInput realPEParams stB.me k m).hdr.ekAPk) =
          Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
            (DY.Libsignal.Composed.Refinement.secretBytes r 6)
            (Symbolic.Swarm.CREF.TR.ekBytes q)) := by
    rcases hopk_cases with ⟨hm0, hk0, _, _⟩ | ⟨oidx, hoidx, hm1, hk1, _, hsec1, _⟩
    · left
      exact ⟨hq_opk.trans hm0,
        by simp [acceptInput, hm0],
        by simp [acceptInput, hk0, hm0]⟩
    · right
      have hopk_len : (keygenOpkSec ks.coinsB oidx).length = 32 :=
        keygenOpkSec_length hwf.2.2.2.2.2 hoidx
      have hbtv : CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx) =
          Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 (keygenOpkSec ks.coinsB oidx) :=
        toByteVec_eq_bytesToVec_of_len hopk_len
      refine ⟨BitVec.ofNat 32 (oidx + 1), CryptoVerification.E2E.u32 (BitVec.ofNat 32 (oidx + 1)),
        CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C
          (Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 (keygenOpkSec ks.coinsB oidx))).privateKey.bytes,
        hq_opk.trans hm1,
        by simp [acceptInput, hm1],
        by simp [acceptInput, hk1, hm1, hbtv], ?_⟩
      change ofU8 ((modelPrims X realPEParams).x25519 _ (CryptoVerification.E2E.vecU8 m.baseKey)) = _
      rw [x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hopk_len m.baseKey,
        hek_q, hsec.2.2.2 _ hsec1]
  have hkem :
      ((modelPrims X realPEParams).kemDecaps
        (acceptInput realPEParams stB.me k m).pqspkBSk
        (acceptInput realPEParams stB.me k m).hdr.kemCt).map ofU8 =
      some ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD []) := by
    change ((modelPrims X realPEParams).kemDecaps
      (CryptoVerification.E2E.vecU8 k.kpkSec) (CryptoVerification.E2E.vecU8 m.kyberCt)).map ofU8 = _
    rw [hk_kpkSec, rpkKg_kemDecaps_modelPrims hAgree' X kseed m.kyberCt,
      syntheticSetupKg_kyberDecapsBytes]
  have hkdf := rpkNew_acceptKeys_eq_pqxdhKdfBytes hAgree' hdh1 hdh2 hdh3 hopk_inp hkem hacc
  dsimp only at hkdf
  obtain ⟨hrk_eq, hck_eq, hpqr_eq, _, _, hpqr_len⟩ := hkdf
  have hmsg_ser : q.inner.serialized = q.message ∧ q.message.length ≥ 8 :=
    signalMessage_tryFrom_ok_serialized_and_len (hq_msg ▸ htry)
  have htheir : (⟨⟨m.idPub⟩⟩ : CryptoGames.LibsignalSession.IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i =>
        (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 0)).getD i.val 0#8)⟩⟩ := by
    refine theirId_eq_of_idPub_toList ?_
    rw [hsec.1, pubBytes_interpOfParams, hid_pub]
  have hour : (⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ :
        CryptoGames.LibsignalSession.IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i =>
        (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 1)).getD i.val 0#8)⟩⟩ := by
    rw [hsec.2.1]
    exact ourId_eq_of_idPriv_kg hAgree' hikB_len hme_btv
  have hspk_p : (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes =
      List.Vector.ofFn (fun i =>
        (clamp (DY.Libsignal.Composed.Refinement.secretBytes r 2)).getD i.val 0#8) := by
    rw [hspk_btv, hsec.2.2.1]
    exact keyPairOf_bytesToVec_privateKey_eq_ofFn realPEParams.C hspk_len
  have hspqr_init :
      (pqxdhSpqrSession realPEParams).init .b2a (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp'
        (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (DY.Libsignal.Refinement.sha256CompressFunction interp')
          (Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
              (DY.Libsignal.Composed.Refinement.secretBytes r 2)
              (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 0)))
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
              (DY.Libsignal.Composed.Refinement.secretBytes r 1)
              (Symbolic.Swarm.CREF.TR.ekBytes q))
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
              (DY.Libsignal.Composed.Refinement.secretBytes r 2)
              (Symbolic.Swarm.CREF.TR.ekBytes q))
            (q.preKeyId.map fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
              (DY.Libsignal.Composed.Refinement.secretBytes r 6)
              (Symbolic.Swarm.CREF.TR.ekBytes q))
            ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD []))).2.2
        [1#8] := by
    rw [hpqr_eq]
    exact spqrPq_init_b2a_eq_spqrInitOf hAgree'
      (mlkemOf_interpOfParams interp realPEParams)
      (hmacFnOf_interpOfParams interp realPEParams) hpqr_len
  obtain ⟨hst0_inv, _⟩ := acceptSt0ModelInvs_of_initializeRecipientSession
    (pqxdhSpqrSession realPEParams) hq_ct m.kyberCt.2 hbase hmsg_ser htheir hour hspk_p
    ⟨hrk_eq, hck_eq, hspqr_init⟩
  obtain ⟨hver_st0, hdecW, _⟩ := tryDecryptFromRecord_ok_to_emptyAsNone hExt' hBridge' hdec
  have hspk_r_len : (DY.Libsignal.Composed.Refinement.secretBytes r 2).length = 32 := by
    rw [hsec.2.2.1]; exact hspk_len
  obtain ⟨_, _, hctr_le, hpq_ne, _, hrk_low, _, ct_w, hct_w, hct_w_len, hmac_fn, hdec_fn⟩ :=
    bobSaltSeed_keys_of_st0Invs hExt' hspk_r_len hst0_inv hdecW
  have hct_eq : ct_w = m.kyberCt.toList := by
    rw [hq_ct] at hct_w
    injection hct_w with h1
    injection h1 with _ h2
    exact h2.symm
  subst hct_eq
  have hS_ck := realSpqrChainKeyKg_eq_spqrChainKeyOf hmatch
  have hp0 : (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 0)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.1]
    exact hcontracts.1.x25519_public_key_length (clamp (keygenIkSec ks.coinsA))
  have hp1 : (pubBytes interp' (DY.Libsignal.Composed.Refinement.secretBytes r 1)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.2.1]
    exact hcontracts.1.x25519_public_key_length (clamp (keygenIkSec ks.coinsB))
  have hmac' := verifyMac_true_imp_bobExpectedMacBytes hp0 hp1 hmsg_ser.1
    (hmac_fn (realOpaqueSem interp) hS_ck)
  have hdec' := hdec_fn (realOpaqueSem interp) hS_ck
  have hdhAgree_eq : ∀ sk pk,
      Symbolic.Swarm.CREF.TR.dhAgreeBytes (interpOfParams interp realPEParams) sk pk =
        Symbolic.Swarm.CREF.TR.dhAgreeBytes interp sk pk := fun sk pk => by
    unfold Symbolic.Swarm.CREF.TR.dhAgreeBytes
    rw [interpOfParams_other interp realPEParams DY.Libsignal.Refinement.x25519AgreementSymbol _ (by decide)]
  have hcc_eq : ∀ rk pk sk,
      Symbolic.Swarm.CREF.TR.createChainKeyBytes (interpOfParams interp realPEParams) rk pk sk =
        Symbolic.Swarm.CREF.TR.createChainKeyBytes interp rk pk sk := fun rk pk sk => by
    unfold Symbolic.Swarm.CREF.TR.createChainKeyBytes
    rw [sha256CompressFunction_interpOfParams, hdhAgree_eq]
  have hbss_eq :
      Symbolic.Swarm.CREF.TR.bobSaltSeedBytes (interpOfParams interp realPEParams) r
        (realOpaqueSem interp) q m.kyberCt.toList =
      Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList := by
    unfold Symbolic.Swarm.CREF.TR.bobSaltSeedBytes
    simp only [sha256CompressFunction_interpOfParams, pubBytes_interpOfParams,
      kyberDecapsBytes_interpOfParams, hdhAgree_eq, hcc_eq]
  have hmac_final :
      Symbolic.Swarm.CREF.TR.bobExpectedMacBytes interp r (realOpaqueSem interp) q m.kyberCt.toList =
        q.message.drop (q.message.length - 8) := by
    have hbm_eq :
        Symbolic.Swarm.CREF.TR.bobExpectedMacBytes (interpOfParams interp realPEParams) r
          (realOpaqueSem interp) q m.kyberCt.toList =
        Symbolic.Swarm.CREF.TR.bobExpectedMacBytes interp r (realOpaqueSem interp) q m.kyberCt.toList := by
      unfold Symbolic.Swarm.CREF.TR.bobExpectedMacBytes
      simp only [sha256CompressFunction_interpOfParams, pubBytes_interpOfParams,
        kyberDecapsBytes_interpOfParams, hdhAgree_eq, hcc_eq]
    dsimp only [interp'] at hmac'
    rwa [hbm_eq] at hmac'
  have hdec_final :
      interp DY.Libsignal.Refinement.aesCbcDecryptSymbol
        [q.inner.ciphertext,
         Symbolic.Swarm.CREF.TR.trCipherKeyBytes (DY.Libsignal.Refinement.sha256CompressFunction interp)
           (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).1
           (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).2,
         (Symbolic.Swarm.CREF.TR.trIvBytes (DY.Libsignal.Refinement.sha256CompressFunction interp)
           (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).1
           (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r (realOpaqueSem interp) q m.kyberCt.toList).2).take 16] =
        some pt := by
    dsimp only [interp'] at hdec'
    rw [sha256CompressFunction_interpOfParams, hbss_eq,
      interpOfParams_other interp realPEParams DY.Libsignal.Refinement.aesCbcDecryptSymbol _ (by decide)] at hdec'
    exact hdec'
  have hinner_ver : q.inner.messageVersion =
      BitVec.ofNat 8 DY.Libsignal.TripleRatchet.messageVersion.toNat := by
    exact version_eq_four_of_st0_eq hver_st0
  have hopk_out :
      (q.preKeyId = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ q.preKeyId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
        stB.oneTime[oidx]? =
          some (BitVec.ofNat 32 (oidx + 1),
            some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB oidx)))) := by
    rcases hopk_cases with ⟨hm0, _, ht0, hs0⟩ | ⟨oidx, hoidx, hm1, _, ht1, hs1, hget⟩
    · exact Or.inl ⟨hq_opk.trans hm0, ht0, hs0⟩
    · exact Or.inr ⟨oidx, hoidx, hq_opk.trans hm1, ht1, hs1, hget⟩
  exact
    { parse_eq := hparse_w
      ver_eq := hq_ver
      spk_eq := hq_spk.trans hspk_id
      id_eq := by rw [hq_ik]; exact congrArg ecKey hid_pub
      kpk_q := hq_kpk.trans (congrArg some hkpk_id)
      kpk_range := hkpk_range
      pqsk_eq := hpqsk
      kseed_eq := hkseed
      ct_q := hq_ct
      ct_len := m.kyberCt.2
      opk_cases := hopk_out
      tryFrom_ok := hq_msg ▸ htry
      inner_ver := hinner_ver
      ctr_le := hctr_le
      pqRatchet_ne := hpq_ne
      baseKey_ec := by rw [hq_bk]; rfl
      baseKey_ok := hbase
      rk_not_low := hrk_low
      mac_eq := hmac_final
      dec_eq := hdec_final }

private theorem rpkKg_accept_contract {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {c : CliCallKg} {out : HwBytes} {stB : PqParty}
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hrecvContract : BobPrekeyRecvContract stB c 0 out) :
    ∃ (body : HwBytes) (q : PreKeyFields) (kpkId : BitVec 32) (pqskTerm : DY.Bytes)
      (kseed ct_wire : HwBytes) (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes),
      c.stdin = wirePrekey :: body ∧
      RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
        kpkId pqskTerm kseed ct_wire opkTerm? opkSec? ∧
      ∀ g' ss' vis',
        ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ →
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ →
        FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q := by
  obtain ⟨body, q, m, k, dk, st1, expected, st_dec, X,
    hstdin, hparse, hq_ver, hq_msg, hq_opk, hq_spk, hq_kpk, hq_ct, hq_bk, hq_ik,
    htry, htrust, hpre, _, _, hacc, hdec, hmk⟩ := hrecvContract.exit_zero_model rfl
  have hparse_w : DY.Libsignal.PQXDH.Refinement.parsePreKeyWire c.stdin = some q := by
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
  have hkpk_data :
      ∃ (pqskTerm : DY.Bytes) (kseed : HwBytes),
        1 ≤ m.kpkId.toNat ∧ m.kpkId.toNat ≤ ks.nB + 1 ∧
        bobPqskTerm? ks m.kpkId = some pqskTerm ∧
        keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
        k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (kyber1024KeyPair kseed).2 := by
    rcases hkpk_cases with ⟨hk1, _, _, hsec1⟩ | ⟨kidx, hkidx, hkid_eq, _, _, _, hsec2⟩
    · dsimp only [expectedKyberKey] at hsec1
      refine ⟨randTerm 16 64, keygenLrKyberSeed ks.coinsB,
        by rw [hk1]; decide, by rw [hk1]; simp,
        by rw [hk1]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩),
        by rw [hk1]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩), hsec1⟩
    · dsimp only [expectedKyberKey] at hsec2
      have hnat : m.kpkId.toNat = kidx + 2 := by
        rw [hkid_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      have hnat2 : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      refine ⟨randTerm (26 + 10 * kidx) 64, keygenOtKyberSeed ks.coinsB kidx,
        by omega, by omega,
        by rw [hkid_eq]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩),
        by rw [hkid_eq]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩), hsec2⟩
  obtain ⟨pqskTerm, kseed, hkpk_ge, hkpk_le, hpqsk, hkseed, hk_kpkSec⟩ := hkpk_data
  have hopk_data :
      ∃ (opkTerm? : Option DY.Bytes) (opkSec? : Option HwBytes),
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
    {q : PreKeyFields} {ct_wire : HwBytes} {x : PreKeyRepKg}
    (hp : DY.Libsignal.PQXDH.Refinement.parsePreKeyWire b = some q)
    (hct_q : q.kyberCiphertext = some (kyberKey ct_wire))
    (hx : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr b) :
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
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x : PreKeyRepKg} {msg : TRSignalMsg}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x)
    (hx : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr b)
    (hparse0 : DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg) :
    let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
    let r := syntheticSetupKg ks kseed opkSec?
    ∃ (c' : RecvChain) (stSpqr salt seed : DY.Bytes),
      consumeMessageKey (bobInitChainKg keys msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
        msg.pqRatchet (preKeySpqrIndex q) = some (stSpqr, salt) ∧
      gamma interp S g salt = (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r S q ct_wire).1 ∧
      gamma interp S g seed = (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r S q ct_wire).2 ∧
      gamma interp S g msg.ciphertext = q.inner.ciphertext ∧
      gamma interp S g
        (computeMac (trMsgKeys salt seed).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire) =
        gamma interp S g msg.mac ∧
      interp DY.Libsignal.Refinement.aesCbcDecryptSymbol
        [gamma interp S g msg.ciphertext,
         gamma interp S g (trMsgKeys salt seed).cipherKey,
         (gamma interp S g (trMsgKeys salt seed).iv).take 16] = some pt := by
  intro keys r
  obtain ⟨hek_gamma, hct_gamma, hFaith⟩ := rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx
  rcases hFaith with ⟨msg₁, hparse₁, hwire_g, hmac_g, _, hcipher_g, hrk_g, hpq_g, hctr_eq, _⟩
  rw [hparse0] at hparse₁
  cases Option.some.inj hparse₁
  have hctr_le : msg.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps := by
    rw [hctr_eq]; exact hc.ctr_le
  obtain ⟨c', hcmk⟩ := Symbolic.Swarm.CREF.TR.consumeMessageKey_index_zero
    msg.ratchetKey (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter hctr_le 2
  have hpq_ne : gamma interp S g msg.pqRatchet ≠ [] := by
    rw [hpq_g]; exact hc.pqRatchet_ne
  obtain ⟨stSpqr, salt, hspqr, hsalt_gamma⟩ :=
    Symbolic.Swarm.CREF.TR.spqrRecv_init_b2a_of_gamma_ne_nil interp S g keys.pqr
      msg.pqRatchet (preKeySpqrIndex q) hpq_ne
  set seed := (DY.Libsignal.TripleRatchet.kdfCk
    (DY.Libsignal.TripleRatchet.chainKeyAt
      (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter.toNat)).2
  have hmems := setupRandomsAtN_bob_mem ks hwf
  have hg0 : gamma interp S g (randTerm 0 32) = keygenIkSec ks.coinsA := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.1, ks_fresh_ikA]
  have hg5 : gamma interp S g (randTerm 5 32) = keygenIkSec ks.coinsB := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.2.1, ks_fresh_ikB]
  have hg10 : gamma interp S g (randTerm 10 32) = keygenSpkSec ks.coinsB := by
    rw [gamma_randTerm_of_setup hsetup (by decide) hmems.2.2.1, ks_fresh_spkB]
  have hpk0 : gamma interp S g (DY.DiffieHellman.dhPk (randTerm 0 32)) =
      pubBytes interp (keygenIkSec ks.coinsA) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_dhPk, hg0]; rfl
  have hpk5 : gamma interp S g (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      pubBytes interp (keygenIkSec ks.coinsB) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_dhPk, hg5]; rfl
  have hss_gamma :
      gamma interp S g
        ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD
          (DY.PQKem.kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct_wire]).getD [] := by
    rw [← hct_gamma]
    exact gamma_bobKemShareN hwf hsetup hnk hc.kpk_q hc.pqsk_eq hc.kseed_eq
      (hct_gamma.symm ▸ hc.ct_q) (hct_gamma.symm ▸ hc.ct_len)
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hopk_gamma :
      Option.map (gamma interp S g) (opkTerm?.map (agree x.ek ·)) =
      q.preKeyId.map fun _ =>
        Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
          (DY.Libsignal.Composed.Refinement.secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q) := by
    rcases hc.opk_cases with ⟨hp0, ht0, _⟩ | ⟨oidx, hoidx, hp1, ht1, hs1, _⟩
    · simp [hp0, ht0]
    · have hgo : gamma interp S g (randTerm (22 + 10 * oidx) 32) = keygenOpkSec ks.coinsB oidx := by
        rw [gamma_randTerm_of_setup hsetup (by decide) (hmems.2.2.2.2 oidx hoidx).1,
          ks_fresh_opkB ks hoidx]
      simp only [hp1, ht1, Option.map_some, Symbolic.Swarm.CREF.TR.gamma_agree interp hcontracts.1,
        hgo, hek_gamma]
      dsimp only [r]
      rw [hsec.2.2.2 _ hs1]
      rfl
  have hikm_gamma :
      gamma interp S g
        (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
          (opkTerm?.map (agree x.ek ·))
          ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD
            (DY.PQKem.kemRejKey pqskTerm x.ct))) =
      Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
          (DY.Libsignal.Composed.Refinement.secretBytes r 2)
          (pubBytes interp (DY.Libsignal.Composed.Refinement.secretBytes r 0)))
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
          (DY.Libsignal.Composed.Refinement.secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
          (DY.Libsignal.Composed.Refinement.secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q))
        (q.preKeyId.map fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
          (DY.Libsignal.Composed.Refinement.secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q))
        ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp r ct_wire).getD []) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_pqxdhIkm, hopk_gamma,
      Symbolic.Swarm.CREF.TR.gamma_agree interp hcontracts.1,
      Symbolic.Swarm.CREF.TR.gamma_agree interp hcontracts.1,
      Symbolic.Swarm.CREF.TR.gamma_agree interp hcontracts.1,
      hpk0, hg5, hg10, hek_gamma, hss_gamma, hsec.1, hsec.2.1, hsec.2.2.1,
      syntheticSetupKg_kyberDecapsBytes]
    rfl
  have hkdf := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp S g
    (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
      (opkTerm?.map (agree x.ek ·))
      ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD
        (DY.PQKem.kemRejKey pqskTerm x.ct)))
  dsimp only at hkdf
  rw [hikm_gamma] at hkdf
  obtain ⟨hrk_kdf, _, hpqr_kdf⟩ := hkdf
  have hck0_gamma :
      gamma interp S g (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 =
      Symbolic.Swarm.CREF.TR.createChainKeyBytes interp
        (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (DY.Libsignal.Refinement.sha256CompressFunction interp)
          (Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
              (DY.Libsignal.Composed.Refinement.secretBytes r 2)
              (pubBytes interp (DY.Libsignal.Composed.Refinement.secretBytes r 0)))
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
              (DY.Libsignal.Composed.Refinement.secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes q))
            (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
              (DY.Libsignal.Composed.Refinement.secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes q))
            (q.preKeyId.map fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
              (DY.Libsignal.Composed.Refinement.secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes q))
            ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp r ct_wire).getD []))).1
        q.inner.senderRatchetKey.bytes.toList
        (DY.Libsignal.Composed.Refinement.secretBytes r 2) := by
    dsimp only [keys, bobHandshakeKeysKg]
    rw [Symbolic.Swarm.CREF.TR.gamma_createChain_snd interp hcontracts.1, hrk_kdf, hrk_g, hg10,
      hsec.2.2.1]
  have hsalt_eq : gamma interp S g salt =
      (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r S q ct_wire).1 := by
    rw [hsalt_gamma]
    dsimp only [keys, bobHandshakeKeysKg]
    rw [hpqr_kdf]; rfl
  have hseed_eq : gamma interp S g seed =
      (Symbolic.Swarm.CREF.TR.bobSaltSeedBytes interp r S q ct_wire).2 := by
    dsimp only [seed]
    rw [Symbolic.Swarm.CREF.TR.gamma_kdfCk_snd, Symbolic.Swarm.CREF.TR.gamma_chainKeyAt, hctr_eq,
      hck0_gamma]
    rfl
  have hck_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_cipherKey interp S g salt seed
  have hmk_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_macKey interp S g salt seed
  have hiv_tmk := Symbolic.Swarm.CREF.TR.gamma_trMsgKeys_iv interp S g salt seed
  have hmac_eq :
      gamma interp S g
        (computeMac (trMsgKeys salt seed).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire) =
      gamma interp S g msg.mac := by
    rw [Symbolic.Swarm.CREF.TR.gamma_computeMac, hmk_tmk, hsalt_eq, hseed_eq,
      Symbolic.Swarm.CREF.TR.gamma_serializedIk, Symbolic.Swarm.CREF.TR.gamma_serializedIk,
      hpk0, hpk5, hwire_g, hmac_g, ← hsec.1, ← hsec.2.1]
    exact hc.mac_eq
  have hdec_eq :
      interp DY.Libsignal.Refinement.aesCbcDecryptSymbol
        [gamma interp S g msg.ciphertext,
         gamma interp S g (trMsgKeys salt seed).cipherKey,
         (gamma interp S g (trMsgKeys salt seed).iv).take 16] = some pt := by
    rw [hcipher_g, hck_tmk, hiv_tmk, hsalt_eq, hseed_eq]
    exact hc.dec_eq
  exact ⟨c', stSpqr, salt, seed, hcmk, hspqr, hsalt_eq, hseed_eq, hcipher_g, hmac_eq, hdec_eq⟩

private theorem rpkKg_reps_nonempty {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?) :
    ∃ x, x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr b := by
  obtain ⟨v, f, mac, _hv, hb, hmac_len, hv3, hv4, hrk_len, hc_lt, hpc_lt,
    hver_m, hrk_m, hctr_m, _hpc_m, hct_m⟩ :=
    DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform q.message q.inner hc.tryFrom_ok
  let rk_term := Symbolic.Swarm.CREF.TR.RecvRep.x25519KeyTerm f.ratchetKey
  let ct_term := DY.Libsignal.Composed.Refinement.litOf f.ciphertext
  let pq_term := DY.Libsignal.Composed.Refinement.litOf q.inner.pqRatchet
  let mac_term := DY.Libsignal.Composed.Refinement.litOf mac
  let wire := DY.TrWire.trWireMsg (UInt8.ofNat f.version) rk_term
    (UInt32.ofNat f.counter) (UInt32.ofNat f.previousCounter) ct_term pq_term v
  let msgTerm := DY.Concat.concat wire mac_term
  let msg : TRSignalMsg :=
    { wire := wire, mac := mac_term, version := UInt8.ofNat f.version % 16,
      ratchetKey := rk_term, counter := UInt32.ofNat f.counter,
      ciphertext := ct_term, pqRatchet := pq_term }
  have hrk_gamma : gamma interp S g rk_term = f.ratchetKey :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_x25519KeyTerm interp S g f.ratchetKey hrk_len
  have hct_gamma : gamma interp S g ct_term = f.ciphertext :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g f.ciphertext
  have hpq_gamma : gamma interp S g pq_term = q.inner.pqRatchet :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g q.inner.pqRatchet
  have hmac_gamma : gamma interp S g mac_term = mac :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g mac
  have hmac_sym_len : mac_term.length = DY.Trunc.trunc8Length := by
    dsimp only [mac_term]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.length_litOf, hmac_len]; rfl
  have hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg msgTerm = some msg :=
    Symbolic.Swarm.CREF.TR.RecvRep.parseTrSignalMsg_concat_trWireMsg f.version rk_term f.counter
      f.previousCounter ct_term pq_term v mac_term hmac_sym_len
  have hv_toNat : (UInt8.ofNat f.version).toNat = f.version := Nat.mod_eq_of_lt (by omega)
  have hc_toNat : (UInt32.ofNat f.counter).toNat = f.counter := Nat.mod_eq_of_lt hc_lt
  have hpc_toNat : (UInt32.ofNat f.previousCounter).toNat = f.previousCounter :=
    Nat.mod_eq_of_lt hpc_lt
  have hwire_gamma : gamma interp S g wire =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire) v f q.inner.pqRatchet := by
    dsimp only [wire]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_trWireMsg, hrk_gamma, hct_gamma, hpq_gamma,
      hv_toNat, hc_toNat, hpc_toNat]
    cases f; rfl
  have hb_inst : q.message =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire) v f q.inner.pqRatchet ++ mac :=
    hb (g.addr wire) q.inner.pqRatchet
  have hmsg_gamma : gamma interp S g msgTerm = q.message := by
    dsimp only [msgTerm]
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_concat, hwire_gamma, hmac_gamma, ← hb_inst]
  have hmac8 : mac.length = 8 := hmac_len
  have htake : q.message.take (q.message.length - 8) =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire) v f q.inner.pqRatchet := by
    rw [hb_inst, List.length_append, hmac8, Nat.add_sub_cancel]
    exact List.take_left' rfl
  have hdrop : q.message.drop (q.message.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac8, Nat.add_sub_cancel]
    exact List.drop_left' rfl
  have hmsg_ak : msgTerm.AttackerKnows tr := by
    apply DY.Concat.attacker_knows_concat
    · exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _
        (Symbolic.Swarm.CREF.TR.RecvRep.knows_x25519KeyTerm _ _)
        (Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf _ _)
        (Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf _ _)
    · exact Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf _ _
  let ekBytes := (q.baseKey.take 33).drop 1
  let ekTerm := DY.Libsignal.Composed.Refinement.litOf ekBytes
  let ctTerm := DY.Libsignal.Composed.Refinement.litOf ct_wire
  have hbk_eq : q.baseKey.take 33 = ecKey (gamma interp S g ekTerm) := by
    rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf]
    exact hc.baseKey_ec
  have hopk_named : ∃ used, DY.Libsignal.Composed.Refinement.Keygen.OpkNamedKeygen ks b used := by
    rcases hc.opk_cases with ⟨hp0, _, _⟩ | ⟨oidx, hoidx, hp1, _, _, _⟩
    · exact ⟨false, q, hc.parse_eq, hp0⟩
    · refine ⟨true, q, hc.parse_eq, BitVec.ofNat 32 (oidx + 1), hp1, ?_, ?_⟩ <;>
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
        omega
  refine ⟨⟨ekTerm, ctTerm, msgTerm⟩,
    Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf ekBytes tr,
    Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf ct_wire tr,
    hmsg_ak,
    ⟨q, hc.parse_eq, hbk_eq,
      by rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf]; exact hc.ct_q,
      hmsg_gamma.symm, hc.ver_eq, hc.spk_eq,
      ⟨kpkId, hc.kpk_q, hc.kpk_range.1, hc.kpk_range.2⟩,
      hc.id_eq, hopk_named⟩,
    ⟨q, hc.parse_eq, msg, hparse,
      by dsimp only [msg]; rw [hwire_gamma, htake],
      by dsimp only [msg]; rw [hmac_gamma, hdrop],
      by
        dsimp only [msg, mac_term]
        unfold DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg
          DY.Libsignal.Composed.Refinement.litOf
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

/-! ## 5A. Trace Invariants on `runTraceN ks ss'` (`TraceIkOk`, `TraceOkR`, `AliceKemLen32`, Plaintexts) -/

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr =>
    DY.Trace.le_trans _ _ _ ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property
      (runSteps_le ss (s.next tr))

private theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

private theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable DY.Libsignal.Composed.reachability →
    DY.Libsignal.Composed.Refinement.StepsWF ss tr →
    (runSteps ss tr).Reachable DY.Libsignal.Composed.reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (DY.Trace.Reachable.Step s.toInput hpre h) hwf

private theorem runTraceN_reachable_of_explains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability :=
  runSteps_reachable ss (setupTraceN ks) hexp.2.2.2.1.2.1 hexp.2.2.2.1.2.2.1

private theorem step_cls_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls] at h
  exact ⟨_, rfl⟩

private theorem no_registerCorrupt_of_matchesEventsAtKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx
  | _, _, _, _, _, _, .nil hinv, s, hs, p, skIdx => by
    obtain ⟨_, rfl⟩ := step_cls_invisible_eq_network (hinv s hs)
    intro h; cases h
  | _, _, _, _, _, _, .run1 hpre hrm hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨_, rfl⟩ := step_cls_invisible_eq_network (hpre s h1)
      intro h; cases h
    · rcases List.mem_cons.mp h2 with rfl | h3
      · intro h; rw [h] at hrm; cases hrm.1
      · exact no_registerCorrupt_of_matchesEventsAtKeygen hrest s h3 p skIdx
  | _, _, _, _, _, _, .run0 hpre _ hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨_, rfl⟩ := step_cls_invisible_eq_network (hpre s h1)
      intro h; cases h
    · exact no_registerCorrupt_of_matchesEventsAtKeygen hrest s h2 p skIdx
  | _, _, _, _, _, _, .env (ev := ev₀) hpre hem hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨_, rfl⟩ := step_cls_invisible_eq_network (hpre s h1)
      intro h; cases h
    · rcases List.mem_cons.mp h2 with rfl | h3
      · cases ev₀ with
        | leak _ _ => intro h; subst h; exact hem.2.1
        | breakDH => rw [hem.1]; intro h; cases h
        | breakKEM => rw [hem.1]; intro h; cases h
        | invertDH _ _ => obtain ⟨_, hs_eq, _⟩ := hem; rw [hs_eq]; intro h; cases h
        | invertKEM _ _ => obtain ⟨_, hs_eq, _⟩ := hem; rw [hs_eq]; intro h; cases h
        | registerCorrupt _ _ => exact False.elim hem
      · exact no_registerCorrupt_of_matchesEventsAtKeygen hrest s h3 p skIdx
  | _, _, _, _, _, _, .clear hrest, s, hs, p, skIdx =>
    no_registerCorrupt_of_matchesEventsAtKeygen hrest s hs p skIdx

private theorem run_discard_snd_kg {α : Type} (f : DY.Traceful α) (tr : ExecTrace) :
    ((f >>= fun _ => Pure.pure ()).run tr).2.val = (f.run tr).2.val := by
  rw [DY.Traceful.run_bind]
  rcases h : f.run tr with ⟨_ | a, tr₁⟩
  · rfl
  · dsimp only
    rw [DY.Traceful.run_pure]

private theorem step_next_eq_of_hasStep (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (DY.Libsignal.Composed.Refinement.stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private def IkEntryOkKg (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry,
    DY.TraceEntryHas.proj ent = some e →
    Symbolic.Swarm.CREF.TR.G1.ShapeId e.st.state.myIk ∧
    Symbolic.Swarm.CREF.TR.G1.ShapeId e.st.state.peerIk) ∧
  (∀ e : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry,
    DY.TraceEntryHas.proj ent = some e →
    e.st.state.kind = .identity → Symbolic.Swarm.CREF.TR.G1.ShapeId e.st.state.sk) ∧
  (∀ e : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry,
    DY.TraceEntryHas.proj ent = some e →
    ∀ p ikPk vkPk h, e.ev = .IdentityRegistered p ikPk vkPk h →
      Symbolic.Swarm.CREF.TR.G1.ShapeId ikPk)

private def TraceIkOkKg (tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length), IkEntryOkKg (tr.at j hj)

private theorem traceIkOkKg_nil : TraceIkOkKg (Trace.nil : ExecTrace) :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

private theorem traceIkOkKg_append {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hent : IkEntryOkKg (DY.TraceEntryHas.inj e)) (htr : TraceIkOkKg tr) :
    TraceIkOkKg (tr.append e) := by
  have hle : tr ≤ tr.append e := DY.Trace.append_le tr e
  intro j hj
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt hle]; exact htr j hlt
  · have heq : j = tr.length := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj; omega
    subst heq
    have hat : (tr.append e).at tr.length hj = DY.TraceEntryHas.inj e := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
    rw [hat]; exact hent

private theorem ikEntryOkKg_other {E : Type} [ExecTraceTypes.Has E] (e : E)
    (h1 : ∀ x : Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry,
      DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) = some x → False)
    (h2 : ∀ x : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry,
      DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) = some x → False)
    (h3 : ∀ x : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry,
      DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) = some x → False) :
    IkEntryOkKg (DY.TraceEntryHas.inj e) :=
  ⟨fun x hx => (h1 x hx).elim, fun x hx => (h2 x hx).elim, fun x hx => (h3 x hx).elim⟩

private def TracefulIkKg {α : Type} (Q : α → Prop) (x : DY.Traceful α) : Prop :=
  ∀ tr : ExecTrace, TraceIkOkKg tr →
    TraceIkOkKg (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

private theorem tracefulIkKg_pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TracefulIkKg Q (Pure.pure a) := by
  intro tr htr; rw [DY.Traceful.run_pure]; exact ⟨htr, fun _ h => Option.some.inj h ▸ ha⟩

private theorem tracefulIkKg_failure {α : Type} {Q : α → Prop} :
    TracefulIkKg Q (Alternative.failure : DY.Traceful α) := by
  intro tr htr; rw [DY.Traceful.run_failure]; exact ⟨htr, fun _ h => nomatch h⟩

private theorem tracefulIkKg_bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : DY.Traceful α} {f : α → DY.Traceful β}
    (hx : TracefulIkKg Q₁ x) (hf : ∀ a, Q₁ a → TracefulIkKg Q₂ (f a)) :
    TracefulIkKg Q₂ (x >>= f) := by
  intro tr htr
  rw [DY.Traceful.run_bind]
  obtain ⟨htr1, hq1⟩ := hx tr htr
  rcases hrun : x.run tr with ⟨_ | a, tr₁⟩
  · dsimp only; exact ⟨by rw [hrun] at htr1; exact htr1, fun _ h => nomatch h⟩
  · dsimp only
    exact hf a (hq1 a (by rw [hrun])) tr₁.val (by rw [hrun] at htr1; exact htr1)

private theorem tracefulIkKg_guardP (p : Prop) [Decidable p] :
    TracefulIkKg (fun _ => p) (guard p : DY.Traceful Unit) := by
  intro tr htr
  by_cases hp : p
  · simp [guard, hp, DY.Traceful.run_pure]; exact htr
  · simp [guard, hp, DY.Traceful.run_failure]; exact htr

private theorem tracefulIkKg_monadLiftErr {α : Type} (x : DY.Err α) :
    TracefulIkKg (fun _ => True) (liftM x : DY.Traceful α) := by
  intro tr htr
  dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
  rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_guardTrace (P : ExecTrace → Bool) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.guardTrace P) := by
  intro tr htr; unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_guardOnTrace (P : ExecTrace → Bool) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.guardTrace P) := by
  intro tr htr; unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_traceLength :
    TracefulIkKg (fun _ => True) DY.Libsignal.TripleRatchet.traceLength := by
  intro tr htr; unfold DY.Libsignal.TripleRatchet.traceLength; rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_getEntry_any {E : Type} [ExecTraceTypes.Has E] (j : Nat) :
    TracefulIkKg (fun _ : E => True) (DY.getEntry j) := by
  intro tr htr; simp only [DY.getEntry_eq_1]; rw [DY.Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem at?_of_le_of_lt {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} (hlt : i < tr₁.length) :
    (tr₂.at? i : Option E) = tr₁.at? i := by
  have hlt2 : i < tr₂.length := Nat.lt_of_lt_of_le hlt (DY.Trace.length_le tr₁ tr₂ hle)
  unfold DY.Trace.at?
  simp only [hlt, hlt2, ↓reduceDIte]
  rw [DY.Trace.at_le tr₁ tr₂ i hlt hle]

private theorem tracefulIkKg_getLocalState (p : Participant) (j : Nat) :
    TracefulIkKg (fun st : DY.Libsignal.TripleRatchet.TRState =>
      Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk)
      (DY.PersistentLocalState.getLocalState p j) := by
  intro tr htr
  have hfst := Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst p j tr
  have hsnd := Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd p j tr
  refine ⟨by rw [hsnd]; exact htr, fun st hst => ?_⟩
  rw [hfst] at hst
  rcases hat : (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with _ | ⟨⟨p', st'⟩⟩
  · rw [hat] at hst; cases hst
  · rw [hat] at hst; dsimp only at hst
    split at hst
    · injection hst with hst_eq; subst hst_eq
      obtain ⟨hlt, hproj⟩ := (DY.Trace.at?_eq_some tr j _).mp hat
      exact (htr j hlt).1 _ (by rw [hproj, DY.TraceEntryHas.inj_proj_eq])
    · cases hst

private theorem tracefulIkKg_getLocalStatePQ (p : Participant) (j : Nat) :
    TracefulIkKg (fun st : PQXDHState =>
      st.kind = .identity → Symbolic.Swarm.CREF.TR.G1.ShapeId st.sk)
      (DY.PersistentLocalState.getLocalState p j) := by
  intro tr htr
  have hfst := Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst p j tr
  have hsnd := Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_snd p j tr
  refine ⟨by rw [hsnd]; exact htr, fun st hst hk => ?_⟩
  rw [hfst] at hst
  rcases hat : (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) with _ | ⟨⟨p', st'⟩⟩
  · rw [hat] at hst; cases hst
  · rw [hat] at hst; dsimp only at hst
    split at hst
    · injection hst with hst_eq; subst hst_eq
      obtain ⟨hlt, hproj⟩ := (DY.Trace.at?_eq_some tr j _).mp hat
      exact (htr j hlt).2.1 _ (by rw [hproj, DY.TraceEntryHas.inj_proj_eq]) hk
    · cases hst

private theorem tracefulIkKg_getKey (p : Participant) (j : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    TracefulIkKg (fun sk => k = .identity → Symbolic.Swarm.CREF.TR.G1.ShapeId sk)
      (DY.Libsignal.PQXDH.getKey p j k) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact tracefulIkKg_bind (tracefulIkKg_getLocalStatePQ p j) fun st hst =>
    tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ hk_eq =>
      tracefulIkKg_pure fun hk => hst (hk_eq.trans hk)

private theorem tracefulIkKg_getEntry_ev (j : Nat) :
    TracefulIkKg (fun e : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry =>
      ∀ p ikPk vkPk h, e.ev = .IdentityRegistered p ikPk vkPk h → Symbolic.Swarm.CREF.TR.G1.ShapeId ikPk)
      (DY.getEntry j) := by
  intro tr htr
  simp only [DY.getEntry_eq_1]; rw [DY.Traceful.run_mk]
  refine ⟨htr, fun e he => ?_⟩
  obtain ⟨hlt, hproj⟩ := (DY.Trace.at?_eq_some tr j e).mp he
  exact (htr j hlt).2.2 e (by rw [hproj, DY.TraceEntryHas.inj_proj_eq])

private theorem tracefulIkKg_lookupIdentity (p : Participant) (j : Nat) :
    TracefulIkKg (fun (r : DY.Bytes × DY.Bytes) => Symbolic.Swarm.CREF.TR.G1.ShapeId r.1)
      (DY.Libsignal.PQXDH.lookupIdentity p j) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine tracefulIkKg_bind (tracefulIkKg_getEntry_ev j) fun e he => ?_
  split
  · next p' ikPk vkPk honest hev =>
    exact tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ _ =>
      tracefulIkKg_pure (he p' ikPk vkPk honest hev)
  · exact tracefulIkKg_failure

private theorem tracefulIkKg_receiveMessage (j : Nat) :
    TracefulIkKg (fun _ => True) (DY.Network.receiveMessage j) := by
  simp only [DY.Network.receiveMessage_eq_1]
  exact tracefulIkKg_bind (tracefulIkKg_getEntry_any j) fun _ _ => tracefulIkKg_pure trivial

private theorem tracefulIkKg_receiveSignalMsg (j : Nat) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.receiveSignalMsg j) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine tracefulIkKg_bind (tracefulIkKg_receiveMessage j) fun _ _ => ?_
  split
  · exact tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ _ => tracefulIkKg_pure trivial
  · exact tracefulIkKg_failure

private theorem tracefulIkKg_sendMessage (m : DY.Bytes) :
    TracefulIkKg (fun _ => True) (DY.Network.sendMessage m) := by
  intro tr htr
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]; rw [DY.Traceful.run_mk]
  refine ⟨traceIkOkKg_append (ikEntryOkKg_other (NetE m)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_genRand (sz : Nat) :
    TracefulIkKg (fun b => sz = 32 → Symbolic.Swarm.CREF.TR.G1.ShapeId b) (DY.Random.genRand sz) := by
  intro tr htr
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure]
  refine ⟨traceIkOkKg_append (ikEntryOkKg_other (RndE sz)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) htr, fun a ha h32 => ?_⟩
  subst h32
  have ha_eq : a = randTerm tr.length 32 := (Option.some.inj ha).symm
  rw [ha_eq]
  exact Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 tr.length

private theorem tracefulIkKg_logEvent (ev : DY.Libsignal.TripleRatchet.TREvent) :
    TracefulIkKg (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr htr
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  refine ⟨traceIkOkKg_append (ikEntryOkKg_other ({ ev := ev } : Symbolic.Swarm.COMPOSED.CompTrace.TREntry)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_logEventC (ev : DY.Libsignal.Composed.ComposedEvent) :
    TracefulIkKg (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr htr
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  refine ⟨traceIkOkKg_append (ikEntryOkKg_other ({ ev := ev } : Symbolic.Swarm.COMPOSED.CompTrace.CEntry)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) htr, fun _ _ => trivial⟩

private theorem tracefulIkKg_logEventPQ {ev : PQXDHEvent}
    (hev : ∀ p ikPk vkPk h, ev = .IdentityRegistered p ikPk vkPk h → Symbolic.Swarm.CREF.TR.G1.ShapeId ikPk) :
    TracefulIkKg (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr htr
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  refine ⟨traceIkOkKg_append ⟨fun _ h => ?_, fun _ h => ?_, fun e he p ikPk vkPk h hEq => ?_⟩ htr, fun _ _ => trivial⟩
  · cases h
  · cases h
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at he; cases Option.some.inj he
    exact hev p ikPk vkPk h hEq

private theorem tracefulIkKg_storeLocalState (p : Participant)
    {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk) :
    TracefulIkKg (fun _ => True) (DY.PersistentLocalState.storeLocalState p st) := by
  intro tr htr
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]; rw [DY.Traceful.run_mk]
  refine ⟨traceIkOkKg_append ⟨fun e he => ?_, fun _ h => ?_, fun _ h => ?_⟩ htr, fun _ _ => trivial⟩
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at he; cases Option.some.inj he; exact hst
  · change none = some _ at h; cases h
  · change none = some _ at h; cases h

private theorem tracefulIkKg_storeLocalStatePQ (p : Participant) {st : PQXDHState}
    (hst : st.kind = .identity → Symbolic.Swarm.CREF.TR.G1.ShapeId st.sk) :
    TracefulIkKg (fun _ => True) (DY.PersistentLocalState.storeLocalState p st) := by
  intro tr htr
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]; rw [DY.Traceful.run_mk]
  refine ⟨traceIkOkKg_append ⟨fun _ h => ?_, fun e he hk => ?_, fun _ h => ?_⟩ htr, fun _ _ => trivial⟩
  · change none = some _ at h; cases h
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at he; cases Option.some.inj he; exact hst hk
  · change none = some _ at h; cases h

private theorem tracefulIkKg_logMessageKeyAndStore (me : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (dir : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx prevIdx : Nat)
    {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk) :
    TracefulIkKg (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx prevIdx st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => tracefulIkKg_storeLocalState me hst

private theorem tracefulIkKg_logSkippedKeys (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (ck : DY.Bytes) (idx : UInt32) (n : Nat),
      TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx srcIdx ck idx n)
  | _, _, 0 => tracefulIkKg_pure trivial
  | _, idx, n + 1 =>
    tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
      tracefulIkKg_logSkippedKeys s pk rIdx srcIdx _ (idx + 1) n

private theorem tracefulIkKg_verifyMacAndDecrypt (st : DY.Libsignal.TripleRatchet.TRState)
    (msg : TRSignalMsg) (pqSalt seed : DY.Bytes) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  exact tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ _ =>
    tracefulIkKg_monadLiftErr _

private theorem tracefulIkKg_ensureReceiverChain {st : DY.Libsignal.TripleRatchet.TRState}
    (pk : DY.Bytes)
    (hst : Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk) :
    TracefulIkKg (fun (p : DY.Libsignal.TripleRatchet.TRState × DY.Libsignal.TripleRatchet.RecvChain × Bool) =>
      Symbolic.Swarm.CREF.TR.G1.ShapeId p.1.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId p.1.peerIk)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · exact tracefulIkKg_pure hst
  · refine tracefulIkKg_bind (Q₁ := fun p : DY.Libsignal.TripleRatchet.TRState × DY.Libsignal.TripleRatchet.RecvChain =>
      Symbolic.Swarm.CREF.TR.G1.ShapeId p.1.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId p.1.peerIk)
      ?_ fun _ h => tracefulIkKg_pure h
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    split
    · exact tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ => tracefulIkKg_pure hst
    · exact tracefulIkKg_failure
  · exact tracefulIkKg_failure

private theorem tracefulIkKg_registerIdentity (p : Participant) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  exact tracefulIkKg_bind (tracefulIkKg_guardOnTrace _) fun _ _ =>
    tracefulIkKg_bind (tracefulIkKg_genRand 32) fun sk hsk =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by
        injection h with _ hik; subst hik
        exact Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (hsk rfl)) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
            tracefulIkKg_storeLocalStatePQ p fun _ => hsk rfl

private theorem tracefulIkKg_genSignedPrekey (b : Participant) (i : Nat) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b i) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  exact tracefulIkKg_bind (tracefulIkKg_getKey b i .identity) fun _ _ =>
    tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_genRand 64) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_storeLocalStatePQ b fun h => by cases h) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
              tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
                tracefulIkKg_pure trivial

private theorem tracefulIkKg_genPQPrekey (b : Participant) (i : Nat) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.genPQPrekey b i) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact tracefulIkKg_bind (tracefulIkKg_getKey b i .identity) fun _ _ =>
    tracefulIkKg_bind (tracefulIkKg_genRand 64) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_genRand 64) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_storeLocalStatePQ b fun h => by cases h) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
              tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
                tracefulIkKg_pure trivial

private theorem tracefulIkKg_genOneTimePrekey (b : Participant) :
    TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ =>
    tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_storeLocalStatePQ b fun h => by cases h) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
          tracefulIkKg_pure trivial

private theorem tracefulIkKg_genPrekeyPairs (p : Participant) (hId : Nat) :
    ∀ n : Nat, TracefulIkKg (fun _ => True) (genPrekeyPairs p hId n)
  | 0 => tracefulIkKg_pure trivial
  | n + 1 =>
    tracefulIkKg_bind (tracefulIkKg_genPrekeyPairs p hId n) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_genOneTimePrekey p) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_genPQPrekey p hId) fun _ _ =>
          tracefulIkKg_pure trivial

private theorem traceIkOkKg_setupTraceN (ks : KeygenSetup) : TraceIkOkKg (setupTraceN ks) := by
  have hact : TracefulIkKg (fun _ => True) (setupActN ks.alice ks.bob ks.nA ks.nB) := by
    unfold setupActN
    exact tracefulIkKg_bind (tracefulIkKg_registerIdentity ks.alice) fun hA _ =>
      tracefulIkKg_bind (tracefulIkKg_registerIdentity ks.bob) fun hB _ =>
        tracefulIkKg_bind (tracefulIkKg_genSignedPrekey ks.bob hB) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_genPQPrekey ks.bob hB) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_genPrekeyPairs ks.bob hB ks.nB) fun _ _ =>
              tracefulIkKg_bind (tracefulIkKg_genSignedPrekey ks.alice hA) fun _ _ =>
                tracefulIkKg_bind (tracefulIkKg_genPQPrekey ks.alice hA) fun _ _ =>
                  tracefulIkKg_genPrekeyPairs ks.alice hA ks.nA
  exact (hact Trace.nil traceIkOkKg_nil).1

private theorem traceIkOkKg_aliceStart (a b : Participant) (idIdx regIdx : Nat)
    (bh : DY.Libsignal.PQXDH.BundleHandles) {tr : ExecTrace} (htr : TraceIkOkKg tr) :
    TraceIkOkKg ((DY.Libsignal.Composed.aliceStart a b idIdx regIdx bh).run tr).2.val := by
  unfold DY.Libsignal.Composed.aliceStart
  have habort : TraceIkOkKg (tr.append (RndE 32)) :=
    traceIkOkKg_append (ikEntryOkKg_other (RndE 32)
      (fun _ h => by change none = some _ at h; cases h)
      (fun _ h => by change none = some _ at h; cases h)
      (fun _ h => by change none = some _ at h; cases h)) htr
  refine Symbolic.Swarm.COMPOSED.CompTrace.bind_aliceHandshake_at (Inv := TraceIkOkKg)
    a b idIdx regIdx bh tr htr habort fun ikA ikB _ spk _ pqpk _ opk _ hstA hregB _ _ _ _ _ _ _ _ _ => ?_
  obtain ⟨hltA, hprojA⟩ := (DY.Trace.at?_eq_some tr idIdx _).mp hstA
  have hikA : Symbolic.Swarm.CREF.TR.G1.ShapeId ikA := (htr idIdx hltA).2.1 _ (by rw [hprojA, DY.TraceEntryHas.inj_proj_eq]) rfl
  obtain ⟨hltB, hprojB⟩ := (DY.Trace.at?_eq_some tr regIdx _).mp ((DY.Trace.EventLoggedAt_eq_1 ..).mp hregB)
  have hikB : Symbolic.Swarm.CREF.TR.G1.ShapeId ikB := (htr regIdx hltB).2.2 _ (by rw [hprojB, DY.TraceEntryHas.inj_proj_eq]) _ _ _ _ rfl
  have htr2 : TraceIkOkKg ((tr.append (RndE 32)).append (RndE 32)) :=
    traceIkOkKg_append (ikEntryOkKg_other (RndE 32)
      (fun _ h => by change none = some _ at h; cases h)
      (fun _ h => by change none = some _ at h; cases h)
      (fun _ h => by change none = some _ at h; cases h)) habort
  let o := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr ikA ikB spk pqpk opk
  have hbody : TracefulIkKg (fun _ => True) (do
      let dhs ← DY.Random.genRand 32
      let _ ← DY.Network.sendMessage o.ek
      let _ ← DY.Network.sendMessage o.ct
      let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
      DY.ProtocolEvent.logEvent (PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
      let stA := DY.Libsignal.TripleRatchet.initAliceState b (serializedIk o.ikA) (serializedIk o.ikB)
        dhs o.spk o.keys.rk o.keys.ck o.keys.pqr
      DY.ProtocolEvent.logEvent (DY.Libsignal.TripleRatchet.TREvent.InitSession a b (DY.DiffieHellman.dhPk dhs) o.spk)
      DY.ProtocolEvent.logEvent (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
      DY.PersistentLocalState.storeLocalState a stA) :=
    tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
      tracefulIkKg_bind tracefulIkKg_traceLength fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventC _) fun _ _ =>
      tracefulIkKg_storeLocalState a
        ⟨Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk hikA),
         Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk hikB⟩
  exact (hbody _ htr2).1

private theorem traceIkOkKg_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdx : Nat)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (sp : UInt32) {tr : ExecTrace}
    (htr : TraceIkOkKg tr) :
    TraceIkOkKg ((DY.Libsignal.Composed.bobStart b a kh regIdx mh pqIdx sp).run tr).2.val := by
  have hact : TracefulIkKg (fun _ => True)
      (DY.Libsignal.Composed.bobStart b a kh regIdx mh pqIdx sp) := by
    rw [DY.Libsignal.Composed.bobStart_eq_inline]
    have hhs : TracefulIkKg (fun o : DY.Libsignal.PQXDH.BobHandshakeOut =>
        Symbolic.Swarm.CREF.TR.G1.ShapeId o.ikB ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId o.ikA)
        (DY.Libsignal.PQXDH.bobHandshake b a kh regIdx mh.ek mh.ct) := by
      unfold DY.Libsignal.PQXDH.bobHandshake
      apply tracefulIkKg_bind (tracefulIkKg_getKey b kh.ik _); intro ikB hikB
      apply tracefulIkKg_bind (tracefulIkKg_getKey b kh.spk _); intro _ _
      apply tracefulIkKg_bind (tracefulIkKg_getKey b kh.pqspk _); intro _ _
      dsimp only
      split
      · apply tracefulIkKg_bind (tracefulIkKg_getKey b _ _); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_pure (Q := fun _ => True) trivial); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_lookupIdentity a regIdx); intro ikv hikA
        rcases ikv with ⟨ikA, vkA⟩
        dsimp only at hikA ⊢
        apply tracefulIkKg_bind (tracefulIkKg_receiveMessage mh.ek); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_receiveMessage mh.ct); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_guardP _); intro _ _
        split
        · exact tracefulIkKg_pure ⟨Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (hikB rfl), hikA⟩
        · exact tracefulIkKg_failure
      · apply tracefulIkKg_bind (tracefulIkKg_pure (Q := fun _ => True) trivial); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_lookupIdentity a regIdx); intro ikv hikA
        rcases ikv with ⟨ikA, vkA⟩
        dsimp only at hikA ⊢
        apply tracefulIkKg_bind (tracefulIkKg_receiveMessage mh.ek); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_receiveMessage mh.ct); intro _ _
        apply tracefulIkKg_bind (tracefulIkKg_guardP _); intro _ _
        split
        · exact tracefulIkKg_pure ⟨Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (hikB rfl), hikA⟩
        · exact tracefulIkKg_failure
    refine tracefulIkKg_bind hhs fun o ho =>
      tracefulIkKg_bind (tracefulIkKg_receiveSignalMsg mh.msg) fun msg _ => ?_
    refine tracefulIkKg_bind (tracefulIkKg_ensureReceiverChain msg.ratchetKey
      ⟨Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk ho.1,
       Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk ho.2⟩) fun ⟨st, c, ratcheted⟩ hst => ?_
    dsimp only at hst ⊢
    split
    · next seed c' _ =>
      split
      · next spqr' key _ =>
        refine tracefulIkKg_bind (tracefulIkKg_sendMessage key) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_receiveMessage pqIdx) fun pqSalt _ =>
          tracefulIkKg_bind (tracefulIkKg_verifyMacAndDecrypt st msg pqSalt seed) fun _ _ => ?_
        split
        all_goals try (
          refine tracefulIkKg_bind (tracefulIkKg_guardOnTrace _) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ => ?_)
        all_goals refine tracefulIkKg_bind tracefulIkKg_traceLength fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ => ?_
        all_goals split
        all_goals try (
          refine tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => ?_)
        all_goals exact tracefulIkKg_bind (tracefulIkKg_logEventC _) fun _ _ =>
          tracefulIkKg_bind tracefulIkKg_traceLength fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_logSkippedKeys _ _ _ _ _ _ _) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
          tracefulIkKg_logMessageKeyAndStore b _ .receiver _ _ _ _ _ hst
      · exact tracefulIkKg_failure
    · exact tracefulIkKg_failure
  exact (hact tr htr).1

private theorem traceIkOkKg_step_next {tr : ExecTrace} {s : Step}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (htr : TraceIkOkKg tr) :
    TraceIkOkKg (s.next tr) := by
  cases s with
  | network msg =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Network.reachability msg tr]
    dsimp only [DY.Network.reachability]
    exact (tracefulIkKg_sendMessage msg tr htr).1
  | registerIdentity p =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.registerIdentity.reachability p tr]
    dsimp only [DY.Libsignal.PQXDH.registerIdentity.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_registerIdentity p tr htr).1
  | registerCorruptIdentity p skIdx => exact absurd rfl (hnc p skIdx)
  | genSignedPrekey b i =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genSignedPrekey.reachability (b, i) tr]
    dsimp only [DY.Libsignal.PQXDH.genSignedPrekey.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_genSignedPrekey b i tr htr).1
  | genPQPrekey b i =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genPQPrekey.reachability (b, i) tr]
    dsimp only [DY.Libsignal.PQXDH.genPQPrekey.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_genPQPrekey b i tr htr).1
  | genOneTimePrekey b =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genOneTimePrekey.reachability b tr]
    dsimp only [DY.Libsignal.PQXDH.genOneTimePrekey.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_genOneTimePrekey b tr htr).1
  | aliceStart a b idIdx regIdx h =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.aliceStart.reachability (a, b, idIdx, regIdx, h) tr]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, DY.ReachabilityConfig.make]
    exact traceIkOkKg_aliceStart a b idIdx regIdx h htr
  | bobStart b a kh regIdx mh pqIdx sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdx, mh, pqIdx, sp) tr]
    dsimp only [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make]
    exact traceIkOkKg_bobStart b a kh regIdx mh pqIdx sp htr
  | messageEncrypt me si cl pq =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, si, cl, pq) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.messageEncrypt me si cl pq) := by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      exact tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun _ hst =>
        tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_genRand cl) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_sendMessage _) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_receiveMessage pq) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_logMessageKeyAndStore me _ .sender _ _ _ _ _ hst) fun _ _ =>
          tracefulIkKg_sendMessage _
    exact (hact tr htr).1
  | messageEncryptAbort me si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, si) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.messageEncryptAbort me si) := by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
      exact tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_genRand 32) fun _ _ => tracefulIkKg_failure
    exact (hact tr htr).1
  | messageDecrypt me si mi pq sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.messageDecrypt me si mi pq sp) := by
      rw [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      refine tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun st₀ hst₀ =>
        tracefulIkKg_bind (tracefulIkKg_receiveSignalMsg mi) fun msg _ =>
        tracefulIkKg_bind (tracefulIkKg_ensureReceiverChain msg.ratchetKey hst₀) fun ⟨st, c, ratcheted⟩ hst => ?_
      dsimp only
      split
      · next seed c' _ =>
        split
        · next spqr' key _ =>
          refine tracefulIkKg_bind (tracefulIkKg_sendMessage key) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_receiveMessage pq) fun pqSalt _ =>
            tracefulIkKg_bind (tracefulIkKg_verifyMacAndDecrypt st msg pqSalt seed) fun _ _ => ?_
          have hrest : TracefulIkKg (fun _ => True) (do
              DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx si c.chainKey c.index
                (msg.counter.toNat - c.index.toNat)
              DY.ProtocolEvent.logEvent (DY.Libsignal.TripleRatchet.TREvent.Received me st.peer msg.ratchetKey msg.counter ‹_›)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx si
                { st with recv := DY.Libsignal.TripleRatchet.setRecvChain st.recv c', spqr := spqr' }) :=
            tracefulIkKg_bind (tracefulIkKg_logSkippedKeys _ _ _ _ _ _ _) fun _ _ =>
              tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
                tracefulIkKg_logMessageKeyAndStore me _ .receiver _ _ _ _ _ hst
          split
          · exact tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
              tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => hrest
          · exact hrest
        · exact tracefulIkKg_failure
      · exact tracefulIkKg_failure
    exact (hact tr htr).1
  | messageDecryptSkipped me si mi sk pq sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, si, mi, sk, pq, sp) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.messageDecryptSkipped me si mi sk pq sp) := by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun st hst =>
        tracefulIkKg_bind (tracefulIkKg_receiveSignalMsg mi) fun msg _ =>
        tracefulIkKg_bind (tracefulIkKg_getEntry_any sk) fun _ _ => ?_
      split
      · refine tracefulIkKg_bind (tracefulIkKg_guardP _) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_guardTrace _) fun _ _ => ?_
        split
        · next spqr' key _ =>
          exact tracefulIkKg_bind (tracefulIkKg_sendMessage key) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_receiveMessage pq) fun pqSalt _ =>
            tracefulIkKg_bind (tracefulIkKg_verifyMacAndDecrypt st msg pqSalt _) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
            tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ =>
            tracefulIkKg_logMessageKeyAndStore me _ .receiver _ _ _ _ _ hst
        · exact tracefulIkKg_failure
      · exact tracefulIkKg_failure
    exact (hact tr htr).1
  | exposeKey me si k =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeKey.reachability (me, si, k) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.exposeKey me si k) := by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun _ _ => ?_
      cases k with
      | rk | dhs | cks => exact tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => tracefulIkKg_sendMessage _
      | ckr _ =>
        dsimp only; split
        · exact tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => tracefulIkKg_sendMessage _
        · exact tracefulIkKg_failure
    exact (hact tr htr).1
  | exposeSpqr me si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, si) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.exposeSpqr me si) := by
      unfold DY.Libsignal.TripleRatchet.exposeSpqr
      exact tracefulIkKg_bind (tracefulIkKg_getLocalState me si) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => tracefulIkKg_sendMessage _
    exact (hact tr htr).1
  | exposeSkipped sk =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSkipped.reachability sk tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.TripleRatchet.exposeSkipped sk) := by
      unfold DY.Libsignal.TripleRatchet.exposeSkipped
      refine tracefulIkKg_bind (tracefulIkKg_getEntry_any sk) fun _ _ => ?_
      split
      · exact tracefulIkKg_bind (tracefulIkKg_guardTrace _) fun _ _ =>
          tracefulIkKg_bind (tracefulIkKg_logEvent _) fun _ _ => tracefulIkKg_sendMessage _
      · exact tracefulIkKg_failure
    exact (hact tr htr).1
  | compromiseIK p si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseIK.reachability (p, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_bind (tracefulIkKg_getKey p si _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
        tracefulIkKg_sendMessage _) tr htr |>.1
  | compromiseSPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseSPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_bind (tracefulIkKg_getKey b si _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
        tracefulIkKg_sendMessage _) tr htr |>.1
  | compromisePQSPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_bind (tracefulIkKg_getKey b si _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
        tracefulIkKg_sendMessage _) tr htr |>.1
  | compromiseOPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseOPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.ReachabilityConfig.make]
    exact (tracefulIkKg_bind (tracefulIkKg_getKey b si _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_guardOnTrace _) fun _ _ =>
      tracefulIkKg_bind (tracefulIkKg_logEventPQ fun _ _ _ _ h => by cases h) fun _ _ =>
        tracefulIkKg_sendMessage _) tr htr |>.1
  | breakDH =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakDH.reachability () tr]
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, DY.ReachabilityConfig.make, DY.Libsignal.PQXDH.breakDH]
    exact (tracefulIkKg_logEventPQ (ev := .BrokenDH) (fun _ _ _ _ h => by cases h) tr htr).1
  | breakKEM =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakKEM.reachability () tr]
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, DY.ReachabilityConfig.make, DY.Libsignal.PQXDH.breakKEM]
    exact (tracefulIkKg_logEventPQ (ev := .BrokenKEM) (fun _ _ _ _ h => by cases h) tr htr).1
  | invertDH pkIdx =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.invertDH pkIdx) := by
      unfold DY.Libsignal.PQXDH.invertDH
      refine tracefulIkKg_bind (tracefulIkKg_guardOnTrace _) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_receiveMessage pkIdx) fun pk _ => ?_
      cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
      | none => exact tracefulIkKg_failure
      | some sk => exact tracefulIkKg_sendMessage sk
    exact (hact tr htr).1
  | invertKEM pkIdx =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, DY.ReachabilityConfig.make]
    have hact : TracefulIkKg (fun _ => True) (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
      unfold DY.Libsignal.PQXDH.invertKEM
      exact tracefulIkKg_bind (tracefulIkKg_guardOnTrace _) fun _ _ =>
        tracefulIkKg_bind (tracefulIkKg_receiveMessage pkIdx) fun pk _ =>
        tracefulIkKg_bind (tracefulIkKg_monadLiftErr (DY.PQKem.invertKemPublicKey pk)) fun sk _ =>
          tracefulIkKg_sendMessage sk
    exact (hact tr htr).1

private theorem traceIkOkKg_runSteps : ∀ (ss : List Step) (tr : ExecTrace),
    (∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
    TraceIkOkKg tr → TraceIkOkKg (runSteps ss tr)
  | [], _, _, htr => htr
  | s :: ss, tr, hnc, htr =>
    traceIkOkKg_runSteps ss (s.next tr)
      (fun u hu => hnc u (List.mem_cons_of_mem _ hu))
      (traceIkOkKg_step_next (hnc s List.mem_cons_self) htr)

private theorem availableIkShapeId_runTraceN {ks : KeygenSetup}
    {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.ShapeId st.myIk ∧ Symbolic.Swarm.CREF.TR.G1.ShapeId st.peerIk := by
  have htr := traceIkOkKg_runSteps ss (setupTraceN ks) hnc (traceIkOkKg_setupTraceN ks)
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he
  unfold runTraceN at hat
  obtain ⟨hlt, hproj⟩ := (DY.Trace.at?_eq_some (runSteps ss (setupTraceN ks)) j e).mp hat
  exact (htr j hlt).1 e (by rw [hproj, DY.TraceEntryHas.inj_proj_eq])

private theorem tracefulF_genPrekeyPairs {T : ExecTrace} {k : Nat} (p : Participant) (hId : Nat) :
    ∀ n : Nat, Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T k (fun _ _ => True) (genPrekeyPairs p hId n)
  | 0 => Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.pure fun _ _ => trivial
  | n + 1 =>
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind (tracefulF_genPrekeyPairs p hId n) fun _ _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genOneTimePrekey p) fun _ _ _ _ =>
        Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
          (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey p hId) fun _ _ _ _ =>
          Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.pure fun _ _ => trivial

private theorem traceOkR_of_tracefulF {T tr : ExecTrace} {α : Type} {Q : α → Nat → Prop}
    {x : DY.Traceful α}
    (hx : Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T 0 Q x)
    (hT : (x.run tr).2.val ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T tr) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T (x.run tr).2.val := by
  have hT' : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T := by
    rwa [run_discard_snd_kg]
  have h := Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd hx hT' htr
  rwa [run_discard_snd_kg] at h

private theorem traceOkR_setupTraceN {T : ExecTrace} (ks : KeygenSetup)
    (hle : setupTraceN ks ≤ T) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T (setupTraceN ks) := by
  have hact : Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T 0 (fun _ _ => True)
      (setupActN ks.alice ks.bob ks.nA ks.nB) := by
    unfold setupActN
    exact
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity ks.alice) fun hA _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity ks.bob) fun hB _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey ks.bob hB) fun _ _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey ks.bob hB) fun _ _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (tracefulF_genPrekeyPairs ks.bob hB ks.nB) fun _ _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey ks.alice hA) fun _ _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
        (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey ks.alice hA) fun _ _ _ _ =>
      tracefulF_genPrekeyPairs ks.alice hA ks.nA
  exact traceOkR_of_tracefulF hact hle (Symbolic.Swarm.CREF.TR.G1.Spine.traceOkR_nil T)

private theorem tracefulF_invertDH {T : ExecTrace} {k : Nat} (pkIdx : Nat) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
    (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_guardTrace _) fun _ _ _ _ =>
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
      (Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.receiveMessage pkIdx) fun pk _ _ _ => ?_
  cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
  | none => exact Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.failure
  | some sk => exact Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.sendMessage sk

private theorem tracefulF_monadLiftErr {T : ExecTrace} {k : Nat} {α : Type} (x : DY.Err α) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T k (fun _ _ => True) (liftM x : DY.Traceful α) := by
  intro n _ tr _ _ htr
  dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
  rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem tracefulF_invertKEM {T : ExecTrace} {k : Nat} (pkIdx : Nat) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  exact Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
    (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_guardTrace _) fun _ _ _ _ =>
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
      (Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.receiveMessage pkIdx) fun pk _ _ _ =>
    Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.bind
      (tracefulF_monadLiftErr (DY.PQKem.invertKemPublicKey pk)) fun sk _ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.sendMessage sk

private theorem traceOkR_step_next {T tr : ExecTrace} {s : Step}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hT : s.next tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T tr) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T (s.next tr) := by
  cases s with
  | network msg =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Network.reachability msg tr] at hT ⊢
    dsimp only [DY.Network.reachability] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.sendMessage msg) hT htr
  | registerIdentity p =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.registerIdentity.reachability p tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.registerIdentity.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity p) hT htr
  | registerCorruptIdentity p skIdx => exact absurd rfl (hnc p skIdx)
  | genSignedPrekey b i =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genSignedPrekey.reachability (b, i) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.genSignedPrekey.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey b i) hT htr
  | genPQPrekey b i =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genPQPrekey.reachability (b, i) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.genPQPrekey.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey b i) hT htr
  | genOneTimePrekey b =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.genOneTimePrekey.reachability b tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.genOneTimePrekey.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genOneTimePrekey b) hT htr
  | aliceStart a b idIdx regIdx h =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.aliceStart.reachability (a, b, idIdx, regIdx, h) tr] at hT ⊢
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_aliceStart a b idIdx regIdx h) hT htr
  | bobStart b a kh regIdx mh pqIdx sp =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdx, mh, pqIdx, sp) tr] at hT ⊢
    dsimp only [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_bobStart b a kh regIdx mh pqIdx sp) hT htr
  | messageEncrypt me si cl pq =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, si, cl, pq) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_messageEncrypt me si cl pq) hT htr
  | messageEncryptAbort me si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_messageEncryptAbort me si) hT htr
  | messageDecrypt me si mi pq sp =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_messageDecrypt me si mi pq sp) hT htr
  | messageDecryptSkipped me si mi sk pq sp =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, si, mi, sk, pq, sp) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_messageDecryptSkipped me si mi sk pq sp) hT htr
  | exposeKey me si k =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeKey.reachability (me, si, k) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_exposeKey me si k) hT htr
  | exposeSpqr me si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_exposeSpqr me si) hT htr
  | exposeSkipped sk =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSkipped.reachability sk tr] at hT ⊢
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_exposeSkipped sk) hT htr
  | compromiseIK p si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseIK.reachability (p, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_compromiseIK p si) hT htr
  | compromiseSPK b si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseSPK.reachability (b, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_compromiseSPK b si) hT htr
  | compromisePQSPK b si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_compromisePQSPK b si) hT htr
  | compromiseOPK b si =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseOPK.reachability (b, si) tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_compromiseOPK b si) hT htr
  | breakDH =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakDH.reachability () tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, DY.ReachabilityConfig.make, DY.Libsignal.PQXDH.breakDH] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.logEventPQ .BrokenDH) hT htr
  | breakKEM =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakKEM.reachability () tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, DY.ReachabilityConfig.make, DY.Libsignal.PQXDH.breakKEM] at hT ⊢
    exact traceOkR_of_tracefulF (Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF.logEventPQ .BrokenKEM) hT htr
  | invertDH pkIdx =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (tracefulF_invertDH pkIdx) hT htr
  | invertKEM pkIdx =>
    dsimp only [Step.next, Step.toInput] at hT ⊢
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr] at hT ⊢
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, DY.ReachabilityConfig.make] at hT ⊢
    exact traceOkR_of_tracefulF (tracefulF_invertKEM pkIdx) hT htr

private theorem traceOkR_runSteps {T : ExecTrace} : ∀ (ss : List Step) (tr : ExecTrace),
    (∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
    runSteps ss tr ≤ T →
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T tr →
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR T (runSteps ss tr)
  | [], _, _, _, htr => htr
  | s :: ss, tr, hnc, hT, htr =>
    traceOkR_runSteps ss (s.next tr)
      (fun u hu => hnc u (List.mem_cons_of_mem _ hu)) hT
      (traceOkR_step_next (hnc s List.mem_cons_self)
        (DY.Trace.le_trans _ _ _ (runSteps_le ss (s.next tr)) hT) htr)

private theorem traceOkR_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    Symbolic.Swarm.CREF.TR.G1.Spine.TraceOkR (runTraceN ks ss) (runTraceN ks ss) :=
  traceOkR_runSteps ss (setupTraceN ks) hnc (DY.Trace.le_refl _)
    (traceOkR_setupTraceN ks (runSteps_le ss (setupTraceN ks)))

private theorem spStateRk_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpStateRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) (runTraceN ks ss).length st := by
  have htr := traceOkR_runTraceN (ks := ks) hnc
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he
  unfold DY.Trace.at? at hat
  split at hat
  · next hj => exact ((htr j hj).1 e hat).mono_idx (Nat.le_of_lt hj)
  · cases hat

private theorem pqSkAt_of_runTraceN_at? {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {j : Nat} {me : Participant} {st : PQXDHState}
    (h : (runTraceN ks ss).at? j = some (StE me st)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.PQSkAt (runTraceN ks ss) j st := by
  have htr := traceOkR_runTraceN (ks := ks) hnc
  change ((runTraceN ks ss).at? j : Option Symbolic.Swarm.CREF.TR.G1.Ik.IkPQStEntry) =
    some ⟨⟨me, st⟩⟩ at h
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr j hj).2 ⟨⟨me, st⟩⟩ h
  · cases h

private theorem noAliceDone_setupTraceN (ks : KeygenSetup) :
    Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom 0 (setupTraceN ks) := by
  have hgen : ∀ p hId n,
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone (genPrekeyPairs p hId n) := by
    intro p hId n
    induction n with
    | zero =>
      exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure ()))
    | succ n ih =>
      refine Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind ih fun _ =>
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind ?_ fun _ =>
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind ?_ fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure ()))
      · unfold DY.Libsignal.PQXDH.genOneTimePrekey
        exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
          (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_logEvent_pq _ rfl) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_storePQ _ _) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
              (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure _))
      · unfold DY.Libsignal.PQXDH.genPQPrekey
        exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
          (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_getKey _ _ _))) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
              (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
              (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_logEvent_pq _ rfl) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_storePQ _ _) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
              (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
            (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
              (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure _))
  have hreg : ∀ p, Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
      (DY.Libsignal.PQXDH.registerIdentity p) := fun p => by
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_guardTrace _))) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_logEvent_pq _ rfl) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_storePQ _ _
  have hspk : ∀ p hId, Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
      (DY.Libsignal.PQXDH.genSignedPrekey p hId) := fun p hId => by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_getKey _ _ _))) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_logEvent_pq _ rfl) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_storePQ _ _) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure _))
  have hpq : ∀ p hId, Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
      (DY.Libsignal.PQXDH.genPQPrekey p hId) := fun p hId => by
    unfold DY.Libsignal.PQXDH.genPQPrekey
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_getKey _ _ _))) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_logEvent_pq _ rfl) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_storePQ _ _) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
        (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_pure _))
  have hact : Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
      (setupActN ks.alice ks.bob ks.nA ks.nB) := by
    unfold setupActN
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hreg ks.alice) fun hA =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hreg ks.bob) fun hB =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hspk ks.bob hB) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hpq ks.bob hB) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hgen ks.bob hB ks.nB) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hspk ks.alice hA) fun _ =>
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind (hpq ks.alice hA) fun _ =>
      hgen ks.alice hA ks.nA
  simpa only [setupTraceN, DY.Trace.length_eq_1] using hact Trace.nil

private theorem noAliceDone_step_nonAlice {s : Step}
    (hnotA : ∀ a b i r h, s ≠ .aliceStart a b i r h)
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hns : s.cls ≠ .setup) (tr : ExecTrace) :
    Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom tr.length (s.next tr) := by
  cases s with
  | network msg =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Network.reachability msg tr]
    dsimp only [DY.Network.reachability]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .attackerSend msg) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | registerIdentity _ | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _ => exact absurd rfl hns
  | registerCorruptIdentity p skIdx => exact absurd rfl (hnc p skIdx)
  | aliceStart a b i r h => exact absurd rfl (hnotA a b i r h)
  | bobStart b a kh regIdx mh pqIdx sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdx, mh, pqIdx, sp) tr]
    dsimp only [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .bobStart b a kh regIdx mh pqIdx sp 0) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | messageEncrypt me si cl pq =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, si, cl, pq) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .encrypt me si cl pq none) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | messageEncryptAbort me si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, si) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .encryptAbort me si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | messageDecrypt me si mi pq sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .decrypt me si mi pq sp false) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | messageDecryptSkipped me si mi sk pq sp =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, si, mi, sk, pq, sp) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .decryptSkipped me si mi sk pq sp false) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | exposeKey me si k =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeKey.reachability (me, si, k) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .exposeKey me si k) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | exposeSpqr me si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, si) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .exposeSpqr me si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | exposeSkipped sk =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.exposeSkipped.reachability sk tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .exposeSkipped sk) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | compromiseIK p si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseIK.reachability (p, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .compromiseIK p si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | compromiseSPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseSPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .compromiseSPK b si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | compromisePQSPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .compromisePQSPK b si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | compromiseOPK b si =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.compromiseOPK.reachability (b, si) tr]
    dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.ReachabilityConfig.make]
    have h := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .compromiseOPK b si) fun _ _ _ _ _ _ h => by cases h) tr
    simpa only [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act,
      run_discard_snd_kg] using h
  | breakDH =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakDH.reachability () tr]
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, DY.ReachabilityConfig.make]
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .brkDH) fun _ _ _ _ _ _ h => by cases h) tr
  | breakKEM =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.breakKEM.reachability () tr]
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, DY.ReachabilityConfig.make]
    exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_next
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_nonAlice
        (m := .brkKEM) fun _ _ _ _ _ _ h => by cases h) tr
  | invertDH pkIdx =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, DY.ReachabilityConfig.make]
    have h : Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
        (DY.Libsignal.PQXDH.invertDH pkIdx) := by
      unfold DY.Libsignal.PQXDH.invertDH
      refine Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_guardTrace _))) fun _ =>
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
          (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_receiveMessage _))) fun pk => ?_
      cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
      | none =>
        exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix Symbolic.Swarm.CREF.XplSteps.xfix_failure)
      | some sk =>
        exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage sk)
    exact h tr
  | invertKEM pkIdx =>
    dsimp only [Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, DY.ReachabilityConfig.make]
    have hlift : ∀ (x : DY.Err DY.Bytes),
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone (liftM x : DY.Traceful DY.Bytes) := by
      intro x tr'
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
      rw [DY.Traceful.run_mk]
      unfold Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom
      intro i ev hi hev
      rw [DY.Trace.getEventAt_eq_1] at hev
      rcases hat : (tr'.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry) with _ | e
      · rw [hat] at hev; cases hev
      · have hlt := ((DY.Trace.at?_eq_some tr' i e).mp hat).1; omega
    have h : Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDone
        (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
      unfold DY.Libsignal.PQXDH.invertKEM
      exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
          (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_guardTrace _))) fun _ =>
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
          (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_receiveMessage _))) fun pk =>
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_bind
          (hlift (DY.PQKem.invertKemPublicKey pk)) fun sk =>
          Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDone_of_quiet
            (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage sk)
    exact h tr

private theorem aliceStart_kyberCoin_mem_stepView
    (a0 b0 : Participant) (id0 reg0 : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (wrapped : Bool)
    {tr : ExecTrace} {ev : PQXDHEvent} {t : Nat}
    (hok : (Step.aliceStart a0 b0 id0 reg0 bh).ok tr = true)
    (hnot : ¬ tr.EventLoggedAt ev (t + 5))
    (hev : ((Step.aliceStart a0 b0 id0 reg0 bh).next tr).EventLoggedAt ev (t + 5)) :
    (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      DY.Libsignal.Composed.Refinement.stepView (Step.aliceStart a0 b0 id0 reg0 bh) tr wrapped := by
  let s := Step.aliceStart a0 b0 id0 reg0 bh
  have hnext_eq : s.next tr = ((DY.Libsignal.Composed.aliceStart a0 b0 id0 reg0 bh).run tr).2.val := by
    dsimp only [s, Step.next, Step.toInput]
    rw [step_next_eq_of_hasStep DY.Libsignal.Composed.aliceStart.reachability (a0, b0, id0, reg0, bh) tr]
    rfl
  let tr9 (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : ExecTrace :=
    let tr1 := tr.append (RndE 32)
    let tr2 := tr1.append (RndE 32)
    let dhsA := randTerm tr2.length 32
    let rkA := (createChain o.keys.rk o.spk dhsA).1
    let cksA := (createChain o.keys.rk o.spk dhsA).2
    let stA : DY.Libsignal.TripleRatchet.TRState :=
      { peer := b0, myIk := serializedIk o.ikA, peerIk := serializedIk o.ikB,
        rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
        sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
        initiator := true, rIdx := 1,
        recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
        spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }
    let tr3 := tr2.append (RndE 32)
    let tr4 := tr3.append (NetE o.ek)
    let tr5 := tr4.append (NetE o.ct)
    let tr6 := tr5.append (EvE (.AliceDone a0 b0 o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))
    let tr7 := tr6.append (DY.ProtocolEvent.ExecEntryT.mk
      (DY.Libsignal.TripleRatchet.TREvent.InitSession a0 b0 (DY.DiffieHellman.dhPk dhsA) o.spk))
    let tr8 := tr7.append (DY.ProtocolEvent.ExecEntryT.mk
      (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (stA.sessionInfo a0) tr5.length))
    tr8.append (DY.PersistentGlobalState.State.ExecEntryT.mk (DY.PersistentLocalState.LocalState.mk a0 stA))
  let P : ExecTrace → Prop := fun tr' => tr' = tr ∨ tr' = tr.append (RndE 32) ∨ ∃ o, tr' = tr9 o
  have hInv : P (s.next tr) := by
    rw [hnext_eq]
    dsimp only [DY.Libsignal.Composed.aliceStart]
    refine Symbolic.Swarm.COMPOSED.CompTrace.bind_aliceHandshake_at (Inv := P) a0 b0 id0 reg0 bh tr
      (Or.inl rfl) (Or.inr (Or.inl rfl)) fun ikA ikBPk _ spkPk _ pqPk _ opk _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    refine Or.inr (Or.inr ⟨Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr ikA ikBPk spkPk pqPk opk, ?_⟩)
    simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
      DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
    rfl
  rcases hInv with h0 | h1 | ⟨o, ho⟩
  · rw [h0] at hev; exact absurd hev hnot
  · rw [h1] at hev
    have hlt : t + 5 < tr.length := by
      rw [DY.Trace.EventLoggedAt_eq_1] at hev
      by_cases hge : t + 5 < tr.length
      · exact hge
      · have heq : t + 5 = tr.length := by
          have hlen := ((DY.Trace.at?_eq_some (tr.append (RndE 32)) (t + 5) _).mp hev).1
          simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen
          omega
        rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj tr (RndE 32) heq none rfl] at hev
        cases hev
    rw [DY.Trace.EventLoggedAt_eq_1, at?_append_of_lt tr (RndE 32) hlt] at hev
    exact absurd ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr hev) hnot
  · have hlen_tr9 : (tr9 o).length = tr.length + 9 := by
      simp [tr9, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have ht_eq : t = tr.length := by
      rw [ho, DY.Trace.EventLoggedAt_eq_1] at hev
      by_cases hlt : t + 5 < tr.length
      · exfalso; apply hnot; rw [DY.Trace.EventLoggedAt_eq_1]
        have hle : tr ≤ tr9 o := by rw [← ho, hnext_eq]; exact ((DY.Libsignal.Composed.aliceStart a0 b0 id0 reg0 bh).run tr).2.property
        exact (at?_of_le_of_lt hle hlt).symm.trans hev
      · have hlt9 : t + 5 < tr.length + 9 := by
          have := ((DY.Trace.at?_eq_some (tr9 o) (t + 5) _).mp hev).1; omega
        have hnot6 : t + 5 ≠ tr.length + 6 := by
          intro h6; dsimp only [tr9] at hev
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
          cases hev
        have hnot7 : t + 5 ≠ tr.length + 7 := by
          intro h7; dsimp only [tr9] at hev
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
          cases hev
        have hnot8 : t + 5 ≠ tr.length + 8 := by
          intro h8; dsimp only [tr9] at hev
          rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
          cases hev
        have hnot04 : ∀ k, k < 5 → t + 5 ≠ tr.length + k := by
          intro k hk hEq; dsimp only [tr9] at hev
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hev
          match k with
          | 4 =>
            rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
            cases hev
          | 3 =>
            rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
            cases hev
          | 2 =>
            rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
            cases hev
          | 1 =>
            rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) none rfl] at hev
            cases hev
          | 0 =>
            rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
              Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by omega) none rfl] at hev
            cases hev
        have h0 := hnot04 0 (by omega); have h1' := hnot04 1 (by omega); have h2 := hnot04 2 (by omega)
        have h3 := hnot04 3 (by omega); have h4 := hnot04 4 (by omega)
        omega
    subst ht_eq
    have hnr : DY.Libsignal.Composed.Refinement.newRandoms tr (tr9 o) =
        [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32), (randTerm (tr.length + 2) 32, 32)] := by
      unfold DY.Libsignal.Composed.Refinement.newRandoms newIndices
      rw [hlen_tr9, show tr.length + 9 - tr.length = 9 by omega]
      simp only [List.range'_succ, List.range'_zero, List.filterMap_cons, List.filterMap_nil]
      have ha : ∀ k, k < 9 → ((tr9 o).at? (tr.length + k) : Option DY.Random.ExecEntryT) =
          if k < 3 then some (RndE 32) else none := by
        intro k hk
        match k with
        | 0 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
            at?_append_eq _ _ (by omega)]; rfl
        | 1 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]; rfl
        | 2 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]; rfl
        | 3 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
        | 4 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
        | 5 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
        | 6 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
        | 7 =>
          dsimp only [tr9]
          rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
        | 8 =>
          dsimp only [tr9]
          rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]; rfl
      have ha0 : ((tr9 o).at? tr.length : Option DY.Random.ExecEntryT) = some (RndE 32) := by simpa using ha 0 (by omega)
      have ha1 : ((tr9 o).at? (tr.length + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) := by simpa using ha 1 (by omega)
      have ha2 : ((tr9 o).at? (tr.length + 1 + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) := by simpa [Nat.add_assoc] using ha 2 (by omega)
      have ha3 : ((tr9 o).at? (tr.length + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 3 (by omega)
      have ha4 : ((tr9 o).at? (tr.length + 1 + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 4 (by omega)
      have ha5 : ((tr9 o).at? (tr.length + 1 + 1 + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 5 (by omega)
      have ha6 : ((tr9 o).at? (tr.length + 1 + 1 + 1 + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 6 (by omega)
      have ha7 : ((tr9 o).at? (tr.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 7 (by omega)
      have ha8 : ((tr9 o).at? (tr.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) : Option DY.Random.ExecEntryT) = none := by simpa [Nat.add_assoc] using ha 8 (by omega)
      simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, Option.map_some, Option.map_none, Nat.add_assoc]
    unfold DY.Libsignal.Composed.Refinement.stepView
    simp only [hok, ↓reduceIte, List.mem_append]
    left
    change _ ∈ DY.Libsignal.Composed.Refinement.aliceVis tr (s.next tr) bh
    rw [ho]
    unfold DY.Libsignal.Composed.Refinement.aliceVis
    rw [hnr]
    simp only [List.map_cons, List.map_nil, DY.Libsignal.Composed.Refinement.aliceDraws,
      DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map]
    right; left; right
    exact ⟨0, by simp [List.mem_range], rfl⟩

private theorem aliceDone_kyberCoin_mem_vis_of_matches
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ {ev : PQXDHEvent} {t : Nat},
        DY.Libsignal.Composed.Refinement.isAliceDone ev = true →
        ¬ tr.EventLoggedAt ev (t + 5) →
        (runSteps ss tr).EventLoggedAt ev (t + 5) →
        (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ vis := by
  have hpre_no : ∀ (pre : List Step) (tr : ExecTrace),
      (∀ u ∈ pre, u.cls = .invisible) →
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom tr.length (runSteps pre tr) := by
    intro pre
    induction pre with
    | nil =>
      intro tr _
      unfold Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom
      intro i ev hi hev
      dsimp only [runSteps] at hev
      rw [DY.Trace.getEventAt_eq_1] at hev
      rcases hat : (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry) with _ | e
      · rw [hat] at hev; cases hev
      · have hlt := ((DY.Trace.at?_eq_some tr i e).mp hat).1; omega
    | cons u us ih =>
      intro tr hinv
      have hu_cls : u.cls = .invisible := hinv u List.mem_cons_self
      have h1 := noAliceDone_step_nonAlice (s := u)
        (fun _ _ _ _ _ h => by rw [h] at hu_cls; cases hu_cls)
        (fun _ _ h => by rw [h] at hu_cls; cases hu_cls)
        (by rw [hu_cls]; decide) tr
      have h2 := ih (u.next tr) (fun x hx => hinv x (List.mem_cons_of_mem _ hx))
      exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.noAliceDoneFrom_trans
        (runSteps_le us (u.next tr)) h1 h2
  have hpre_pres : ∀ (pre : List Step) (tr : ExecTrace) {ev : PQXDHEvent} {idx : Nat},
      (∀ u ∈ pre, u.cls = .invisible) →
      DY.Libsignal.Composed.Refinement.isAliceDone ev = true →
      (runSteps pre tr).EventLoggedAt ev idx → tr.EventLoggedAt ev idx := by
    intro pre tr ev idx hinv had hev
    by_cases hlt : idx < tr.length
    · rw [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
      rwa [← at?_of_le_of_lt (runSteps_le pre tr) hlt]
    · exfalso
      have hget : (runSteps pre tr).getEventAt PQXDHEvent idx = some ev := by
        rw [DY.Trace.EventLoggedAt_eq_1] at hev
        rw [DY.Trace.getEventAt_eq_1, hev]
      have hno := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
        (hpre_no pre tr hinv) (by omega) hget
      rw [had] at hno; cases hno
  intro initIds bobBk tr ss evs vis hme
  induction hme with
  | nil hinv =>
    intro ev t had hnot hev
    exact absurd (hpre_pres _ _ hinv had hev) hnot
  | clear _ ih => exact ih
  | run0 hpre _ hrest ih =>
    intro ev t had hnot hev
    rw [runSteps_append] at hev
    exact ih had (fun h => hnot (hpre_pres _ _ hpre had h)) hev
  | @env initIds₀ bobBk₀ tr₀ pre₀ s₀ ss₀ ev₀ evs₀ v₀ vs₀ hpre hem hrest ih =>
    intro ev t had hnot hev
    rw [runSteps_append] at hev
    have hnot_pre : ¬ (runSteps pre₀ tr₀).EventLoggedAt ev (t + 5) :=
      fun h => hnot (hpre_pres _ _ hpre had h)
    have hnot_s : ¬ (s₀.next (runSteps pre₀ tr₀)).EventLoggedAt ev (t + 5) := by
      intro hs
      have hnc_s : ∀ p skIdx, s₀ ≠ .registerCorruptIdentity p skIdx := by
        cases ev₀ with
        | leak _ _ => intro p skIdx h; subst h; exact hem.2.1
        | breakDH => rw [hem.1]; intro _ _ h; cases h
        | breakKEM => rw [hem.1]; intro _ _ h; cases h
        | invertDH _ _ => obtain ⟨_, h, _⟩ := hem; rw [h]; intro _ _ h'; cases h'
        | invertKEM _ _ => obtain ⟨_, h, _⟩ := hem; rw [h]; intro _ _ h'; cases h'
        | registerCorrupt _ _ => exact False.elim hem
      have hcls_s : s₀.cls = .env := by
        cases ev₀ with
        | leak _ _ => exact hem.1
        | breakDH => rw [hem.1]; rfl
        | breakKEM => rw [hem.1]; rfl
        | invertDH _ _ => obtain ⟨_, h, _⟩ := hem; rw [h]; rfl
        | invertKEM _ _ => obtain ⟨_, h, _⟩ := hem; rw [h]; rfl
        | registerCorrupt _ _ => exact False.elim hem
      have hno := noAliceDone_step_nonAlice
        (fun _ _ _ _ _ h => by rw [h] at hcls_s; cases hcls_s) hnc_s (by rw [hcls_s]; decide) (runSteps pre₀ tr₀)
      by_cases hlt : t + 5 < (runSteps pre₀ tr₀).length
      · apply hnot_pre; rw [DY.Trace.EventLoggedAt_eq_1] at hs ⊢
        rwa [← at?_of_le_of_lt (runSteps_le [s₀] (runSteps pre₀ tr₀)) hlt]
      · have hget : (s₀.next (runSteps pre₀ tr₀)).getEventAt PQXDHEvent (t + 5) = some ev := by
          rw [DY.Trace.EventLoggedAt_eq_1] at hs; rw [DY.Trace.getEventAt_eq_1, hs]
        have := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim hno (by omega) hget
        rw [had] at this; cases this
    exact List.mem_append_right _ (ih had hnot_s hev)
  | @run1 initIds₀ bobBk₀ tr₀ pre₀ s₀ ss₀ ev₀ evs₀ v₀ vs₀ hpre hrm hrest ih =>
    intro ev t had hnot hev
    rw [runSteps_append] at hev
    have hnot_pre : ¬ (runSteps pre₀ tr₀).EventLoggedAt ev (t + 5) :=
      fun h => hnot (hpre_pres _ _ hpre had h)
    by_cases hs : (s₀.next (runSteps pre₀ tr₀)).EventLoggedAt ev (t + 5)
    · by_cases hA : ∃ a0 b0 id0 reg0 bh, s₀ = .aliceStart a0 b0 id0 reg0 bh
      · rcases hA with ⟨a0, b0, id0, reg0, bh, rfl⟩
        have hmem := aliceStart_kyberCoin_mem_stepView a0 b0 id0 reg0 bh
          (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev₀) hrm.2.2.2.2.1 hnot_pre hs
        rw [← hrm.2.2.2.2.2.2.1] at hmem
        exact List.mem_append_left _ hmem
      · exfalso
        have hcls_s := hrm.1
        have hno := noAliceDone_step_nonAlice
          (fun a0 b0 id0 reg0 bh h => hA ⟨a0, b0, id0, reg0, bh, h⟩)
          (fun _ _ h => by rw [h] at hcls_s; cases hcls_s)
          (by rw [hcls_s]; decide) (runSteps pre₀ tr₀)
        by_cases hlt : t + 5 < (runSteps pre₀ tr₀).length
        · apply hnot_pre; rw [DY.Trace.EventLoggedAt_eq_1] at hs ⊢
          rwa [← at?_of_le_of_lt (runSteps_le [s₀] (runSteps pre₀ tr₀)) hlt]
        · have hget : (s₀.next (runSteps pre₀ tr₀)).getEventAt PQXDHEvent (t + 5) = some ev := by
            rw [DY.Trace.EventLoggedAt_eq_1] at hs; rw [DY.Trace.getEventAt_eq_1, hs]
          have := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim hno (by omega) hget
          rw [had] at this; cases this
    · exact List.mem_append_right _ (ih had hs hev)

private theorem aliceKemLen32_of_explainsKeygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hexp : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp S g (runTraceN ks ss) := by
  intro t a b ikA ikB spk pqpk opk ek ct keys hev
  have hnot0 : ¬ (setupTraceN ks).EventLoggedAt
      (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) := by
    intro h0
    have hget : (setupTraceN ks).getEventAt PQXDHEvent (t + 5) =
        some (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) := by
      rw [DY.Trace.EventLoggedAt_eq_1] at h0; rw [DY.Trace.getEventAt_eq_1, h0]
    have hno := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
      (noAliceDone_setupTraceN ks) (Nat.zero_le _) hget
    simp [DY.Libsignal.Composed.Refinement.isAliceDone] at hno
  have hmem := aliceDone_kyberCoin_mem_vis_of_matches hexp.2.2.2.2 (by rfl) hnot0 hev
  have hlen := hexp.2.2.1.1 _ hmem rfl (t + 1) 32 (by decide) (List.mem_singleton.mpr rfl)
  unfold gamma randTerm
  rw [gamma'_pack_random]
  simp only [DY.Libsignal.Composed.Refinement.concretizeRandom, show (32 : Nat) ≠ 0 by decide,
    ↓reduceIte, DY.Libsignal.Composed.Refinement.node]
  exact hlen

private def Draws32FirstKg (tr tr' : ExecTrace) : Prop :=
  tr' = tr ∨ ∃ e : DY.Random.ExecEntryT, (tr'.at? tr.length : Option DY.Random.ExecEntryT) = some e ∧ e.length = 32

private theorem genRand_bind_draws32_kg {α : Type} (f : DY.Bytes → DY.Traceful α) (tr : ExecTrace) :
    Draws32FirstKg tr ((DY.Random.genRand 32 >>= f).run tr).2.val := by
  right
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd]
  let tr₁ := tr.append ({ length := 32 } : DY.Random.ExecEntryT)
  have hle : tr₁ ≤ ((f (randTerm tr.length 32)).run tr₁).2.val :=
    ((f (randTerm tr.length 32)).run tr₁).2.property
  have hlt1 : tr.length < tr₁.length := by
    simp [tr₁, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  refine ⟨{ length := 32 }, ?_, rfl⟩
  change (((f (randTerm tr.length 32)).run tr₁).2.val.at? tr.length : Option DY.Random.ExecEntryT) = _
  rw [at?_of_le_of_lt hle hlt1]
  exact at?_append_eq tr ({ length := 32 } : DY.Random.ExecEntryT) rfl

private theorem preservesTrace_bind_draws32_kg {α β : Type} {x : DY.Traceful α}
    {f : α → DY.Traceful β} {tr : ExecTrace} (hx : (x.run tr).2.val = tr)
    (hf : ∀ a, Draws32FirstKg tr ((f a).run tr).2.val) :
    Draws32FirstKg tr ((x >>= f).run tr).2.val := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, hx]
  cases h : (x.run tr).1 with
  | none => exact .inl rfl
  | some a => exact hf a

private theorem newRandoms_head_kg {tr tr' : ExecTrace} (hd : Draws32FirstKg tr tr')
    {m : DY.Bytes} {k : Nat} {rest : List (DY.Bytes × Nat)}
    (h : DY.Libsignal.Composed.Refinement.newRandoms tr tr' = (m, k) :: rest) :
    m = randTerm tr.length 32 := by
  rcases hd with rfl | ⟨e, he, h32⟩
  · simp [DY.Libsignal.Composed.Refinement.newRandoms, newIndices] at h
  · have hlt : tr.length < tr'.length := ((DY.Trace.at?_eq_some tr' tr.length e).mp he).1
    unfold DY.Libsignal.Composed.Refinement.newRandoms newIndices at h
    rw [show tr'.length - tr.length = (tr'.length - tr.length - 1) + 1 by omega,
      List.range'_succ, List.filterMap_cons, he] at h
    simp only [Option.map_some, List.cons.injEq, Prod.mk.injEq] at h
    rw [← h.1.1, h32]

private theorem ptEntry_mem_vis_is_randTerm32
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ v ∈ vis, v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32] := by
  have hexp_no_pt : ∀ tr tr' v, v ∈ DY.Libsignal.Composed.Refinement.exposures tr tr' → v.kind ≠ .pt := by
    intro tr tr' v hv
    rcases List.mem_append.mp hv with hv | hv <;>
      obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hv
    · unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
      split at hj <;> (try cases hj) <;> (intro h; cases h)
    · unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
      split at hj <;> (try cases hj) <;> (intro h; cases h)
  have hstep_pt : ∀ (s : Step) (tr : ExecTrace) (wrapped : Bool) (v : VisEntry),
      v ∈ DY.Libsignal.Composed.Refinement.stepView s tr wrapped → v.kind = .pt →
      ∃ ts, v.terms = [randTerm ts 32] := by
    intro s tr wrapped v hv hk
    unfold DY.Libsignal.Composed.Refinement.stepView at hv
    rcases List.mem_append.mp hv with hv | hv
    · have hv' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => DY.Libsignal.Composed.Refinement.aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ => DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          DY.Libsignal.Composed.Refinement.encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. =>
          DY.Libsignal.Composed.Refinement.encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
        split at hv
        · exact hv
        · exact (List.mem_filter.mp hv).1
      cases s with
      | aliceStart _ _ _ _ h =>
        dsimp only at hv'
        rcases List.mem_cons.mp hv' with rfl | hv'
        · cases hk
        · have := DY.Libsignal.Composed.Refinement.aliceDraws_kind _ _ hv'
          rw [hk] at this; cases this
      | bobStart _ _ _ _ _ _ _ =>
        dsimp only at hv'
        rcases List.mem_cons.mp hv' with rfl | hv'
        · cases hk
        · rcases List.mem_append.mp hv' with hv' | hv'
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; cases hk
          · cases hopt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with
            | none => rw [hopt] at hv'; cases hv'
            | some _ => rw [hopt] at hv'; simp at hv'; subst hv'; cases hk
      | messageEncrypt me stateIdx coinsLen pqIdx =>
        dsimp only at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr _ with
          | nil => rw [hnr] at hv'; cases hv'
          | cons hd tl =>
            rw [hnr] at hv'
            rcases List.mem_cons.mp hv' with rfl | hv'
            · have hd32 : Draws32FirstKg tr ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr) := by
                dsimp only [Step.next, Step.toInput]
                rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncrypt.reachability
                  (me, stateIdx, coinsLen, pqIdx) tr]
                dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
                unfold DY.Libsignal.TripleRatchet.messageEncrypt
                refine preservesTrace_bind_draws32_kg
                  (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr me stateIdx
                    (Inv := fun t => t = tr) tr rfl) fun st => ?_
                refine preservesTrace_bind_draws32_kg
                  (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _
                    (Inv := fun t => t = tr) tr rfl) fun _ => ?_
                exact genRand_bind_draws32_kg _ tr
              exact ⟨tr.length, by dsimp only; rw [newRandoms_head_kg hd32 hnr]⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; cases hk
        · unfold DY.Libsignal.Composed.Refinement.encSendEntry at hv'
          split at hv'
          · split at hv' <;> (try simp at hv') <;> (try subst hv') <;> cases hk
          · cases hv'
      | messageEncryptAbort me stateIdx =>
        dsimp only at hv'
        cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr _ with
        | nil => rw [hnr] at hv'; cases hv'
        | cons hd tl =>
          rw [hnr] at hv'
          rcases List.mem_cons.mp hv' with rfl | hv'
          · have hd32 : Draws32FirstKg tr ((Step.messageEncryptAbort me stateIdx).next tr) := by
              dsimp only [Step.next, Step.toInput]
              rw [step_next_eq_of_hasStep DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability
                (me, stateIdx) tr]
              dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make]
              unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
              refine preservesTrace_bind_draws32_kg
                (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr me stateIdx
                  (Inv := fun t => t = tr) tr rfl) fun _ => ?_
              exact genRand_bind_draws32_kg _ tr
            exact ⟨tr.length, by dsimp only; rw [newRandoms_head_kg hd32 hnr]⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; cases hk
      | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
        dsimp only [DY.Libsignal.Composed.Refinement.decVis] at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · rcases List.mem_append.mp hv' with hv' | hv'
          · cases hopt : tr.getMessageSentAt _ with
            | none => rw [hopt] at hv'; cases hv'
            | some _ => rw [hopt] at hv'; simp at hv'; subst hv'; cases hk
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; cases hk
        · cases hopt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with
          | none => rw [hopt] at hv'; cases hv'
          | some _ => rw [hopt] at hv'; simp at hv'; subst hv'; cases hk
      | _ => cases hv'
    · exact absurd hk (hexp_no_pt _ _ _ hv)
  intro initIds bobBk tr ss evs vis hme
  induction hme with
  | nil _ => intro _ hv; cases hv
  | clear _ ih => exact ih
  | run0 _ _ _ ih => exact ih
  | run1 _ hrm _ ih =>
    intro v hv hk
    rcases List.mem_append.mp hv with hv | hv
    · rw [hrm.2.2.2.2.2.2.1] at hv
      exact hstep_pt _ _ _ _ hv hk
    · exact ih v hv hk
  | @env _ _ _ _ _ _ ev₀ _ _ _ _ hem _ ih =>
    intro v hv hk
    rcases List.mem_append.mp hv with hv | hv
    · cases ev₀ with
      | leak _ _ =>
        rw [hem.2.2.2.1] at hv
        exact hstep_pt _ _ _ _ hv hk
      | breakDH | breakKEM => rw [hem.2] at hv; cases hv
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hv
        unfold DY.Libsignal.Composed.Refinement.Keygen.invertEntryKg at hv
        cases hopt : DY.Libsignal.Composed.Refinement.lastSent _ _ with
        | none => rw [hopt] at hv; cases hv
        | some _ => rw [hopt] at hv; simp at hv; subst hv; cases hk
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih v hv hk

private theorem trunc8_not_mem_plaintextTermsKg (vis : List VisEntry)
    (hpt : ∀ v ∈ vis, v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32])
    (inp : DY.Bytes) :
    DY.Trunc.trunc8 inp ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis := by
  intro hmem
  unfold DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at hmem
  obtain ⟨v, hv_filt, hu_mem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hv_vis, hk⟩ := List.mem_filter.mp hv_filt
  obtain ⟨ts, hterms⟩ := hpt v hv_vis (eq_of_beq hk)
  rw [hterms, List.mem_singleton] at hu_mem
  have h1 := DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) { input := inp }
  change DY.Bytes.view? (DY.Trunc.trunc8 inp) DY.Trunc.Trunc8.SubF = _ at h1
  have h2 : DY.Bytes.view? (randTerm ts 32) DY.Trunc.Trunc8.SubF = none :=
    DY.BytesView.view?_pack_eq_none _ _
  rw [hu_mem, h2] at h1
  cases h1

private theorem bobTrialGuardKg_of_contract {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    {x : PreKeyRepKg} {msg : TRSignalMsg}
    (hx : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg) :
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
    Symbolic.Swarm.CREF.CliPure.x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
      (realOpaqueSem interp) g' (by rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.2.1)
  have hrk_low : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false :=
    Symbolic.Swarm.CREF.CliPure.x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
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

private theorem runSteps_le_kg : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans tr (s.next tr) (runSteps ss (s.next tr))
      ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property
      (runSteps_le_kg ss (s.next tr))

private abbrev TTRStEntryKg :=
  DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)

private def NoTRStoredKg (tr : ExecTrace) : Prop :=
  ∀ p st i, ¬ Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st i tr

private theorem noTRStoredKg_nil : NoTRStoredKg Trace.nil := fun _ _ _ h => by
  unfold Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt at h
  rw [Trace.at?_eq_some] at h
  exact DY.Trace.nil_length_not_lt _ h.1

private theorem noTRStoredKg_append_nonTRSt {T : Type} [ExecTraceTypes.Has T] {x : T}
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option TTRStEntryKg) = none)
    {tr : ExecTrace} (htr : NoTRStoredKg tr) : NoTRStoredKg (tr.append x) := fun p st i h =>
  htr p st i (Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.trStoredAt_append_other hnone h)

private theorem noTRStoredKg_getKey (p : Participant) (stateIdx : Nat)
    (kind : DY.Libsignal.PQXDH.KeyKind) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p stateIdx) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem noTRStoredKg_registerIdentity (p : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg
      (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ tr h => ?_
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd]
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
    (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
      (noTRStoredKg_append_nonTRSt rfl h))))

private theorem noTRStoredKg_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg
      (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_getKey b idStateIdx .identity) fun _ tr h => ?_
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd]
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, DY.Traceful.run_mk]; dsimp only
  rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd, DY.Traceful.run_pure]
  exact noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
    (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
      (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl h)))))

private theorem noTRStoredKg_genPQPrekey (b : Participant) (idStateIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg
      (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_getKey b idStateIdx .identity) fun _ tr h => ?_
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd]
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, DY.Traceful.run_mk]; dsimp only
  rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd, DY.Traceful.run_pure]
  exact noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
    (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
      (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl h)))))

private theorem noTRStoredKg_genOneTimePrekey (b : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg
      (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey; intro tr h
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd]
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, DY.Traceful.run_mk]; dsimp only
  rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_bind_snd, DY.Traceful.run_pure]
  exact noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl
    (noTRStoredKg_append_nonTRSt rfl (noTRStoredKg_append_nonTRSt rfl h)))

private theorem noTRStoredKg_genPrekeyPairs (p : Participant) (idIdx : Nat) :
    ∀ n, Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoTRStoredKg (genPrekeyPairs p idIdx n)
  | 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | n + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noTRStoredKg_genPrekeyPairs p idIdx n) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noTRStoredKg_genOneTimePrekey p) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noTRStoredKg_genPQPrekey p idIdx) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem noTRStoredKg_setupTraceN (ks : KeygenSetup) : NoTRStoredKg (setupTraceN ks) := by
  unfold setupTraceN setupActN
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_registerIdentity ks.alice) (fun idA => ?_) Trace.nil noTRStoredKg_nil
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_registerIdentity ks.bob) fun idB => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_genSignedPrekey ks.bob idB) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_genPQPrekey ks.bob idB) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_genPrekeyPairs ks.bob idB ks.nB) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_genSignedPrekey ks.alice idA) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (noTRStoredKg_genPQPrekey ks.alice idA) fun _ => ?_
  exact noTRStoredKg_genPrekeyPairs ks.alice idA ks.nA

private theorem mem_availableStatesKeygen_of_trStateStoredAt (ks : KeygenSetup) (ss : List Step)
    {me : Participant} {st : DY.Libsignal.TripleRatchet.TRState} {stH : Nat}
    (hst : Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt me st stH (runTraceN ks ss)) :
    st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss) := by
  unfold Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt at hst
  have hlt : stH < (runTraceN ks ss).length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := TTRStEntryKg) (runTraceN ks ss) stH
    rw [hst] at this; exact this
  have hge : (setupTraceN ks).length ≤ stH := by
    by_contra hlt_setup
    have hinit : stH < (setupTraceN ks).length := Nat.lt_of_not_le hlt_setup
    have hle : setupTraceN ks ≤ runTraceN ks ss :=
      runSteps_le_kg ss (setupTraceN ks)
    have h_at : ((setupTraceN ks).at? stH : Option TTRStEntryKg) = some ⟨⟨me, st⟩⟩ := by
      rw [Trace.at?_eq_some] at hst ⊢
      exact ⟨hinit, by rw [Trace.at_le (setupTraceN ks) (runTraceN ks ss) stH hinit hle]; exact hst.2⟩
    exact noTRStoredKg_setupTraceN ks me st stH h_at
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
  rw [List.mem_map]
  refine ⟨⟨me, st⟩, ?_, rfl⟩
  unfold DY.Libsignal.Composed.Refinement.Keygen.storedStatesN newIndices DY.ExecTrace.getLocalStateAt
  rw [List.mem_filterMap]
  refine ⟨stH, List.mem_range'.mpr ⟨stH - (setupTraceN ks).length, by omega, by omega⟩, ?_⟩
  rw [hst]; rfl

private theorem macKdfSafe_kg_trunc8_inv_strong (ks : KeygenSetup) (ss : List Step)
    (inp₀ : DY.Bytes)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss)) :
    inp₀.AttackerKnows (runTraceN ks ss) ∨
    ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m pqMsg : DY.Bytes)
      (t_s : Nat) (st_s : DY.Libsignal.TripleRatchet.TRState),
      inp₀ = DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt seed).macKey
        (DY.Concat.concat myIk (DY.Concat.concat peerIk
          (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
            (DY.SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m)
            pqMsg))) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      (DY.Concat.concat
        (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
          (DY.SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)
        (DY.Trunc.trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a = randTerm t_s 32 ∧
      st_s ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk ∧
      st_s.peerIk = peerIk ∧
      (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed := by
  have hsafe := Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_of_attackerKnows_reachable hreach hknows
  rcases (Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_trunc8_iff inp₀).mp hsafe with
    hinp_ak | ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, stH, me, st_s,
      hinp_eq, hpq_ak, ht'_ak, ha_eq, hst_at, hmyIk, hpeerIk, hseed⟩
  · exact Or.inl hinp_ak
  · exact Or.inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, st_s,
      hinp_eq, hpq_ak, ht'_ak, ha_eq,
      mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_at, hmyIk, hpeerIk, hseed⟩

private theorem macKdfSafe_kg_kdfExtract_inv {T : ExecTrace} (s i : DY.Bytes)
    (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (hknows : (DY.KdfExtract.kdfExtract s i).AttackerKnows T) :
    Symbolic.Swarm.CREF.TR.G1.KdfInputValidC T s i := by
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidTR_of_attackerKnows_reachable hreach hknows with
    h1 | ⟨h2, _⟩ | h3 | h4 | h5
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr h5)))

private theorem hmac_wire_attackerKnows_inv_memo_of_kdf_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hparse₀ : DY.Libsignal.TripleRatchet.parseTrSignalMsg t₀ = some msg₀)
    (ck₁ salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes)
    (hseed₁ : seed₁ = DY.KdfExtract.kdfExtract ck₁ (DY.Libsignal.TripleRatchet.litByte 0x01))
    (hinp_ak : inp₀.AttackerKnows T)
    (hsh : (gamma' interp S g inp₀).shape =
      (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed₁).macKey
        (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T ∧
      (gamma' interp S g salt₀).shape = (gamma' interp S g salt₁).shape ∧
      (gamma' interp S g seed₀).shape = (gamma' interp S g seed₁).shape := by
  obtain ⟨x₀, _, _, hpack, _, _, _⟩ := Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_unpack_c hparse₀
  have hpack_wire : msg₀.wire = DY.TrWire.trWireMsg x₀.version x₀.senderRatchetKey
      x₀.counter x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation := hpack
  obtain ⟨s₀, i₀, hs₀_sh, hi₀_sh, hinp_eq⟩ :=
    Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hsh
  have hinp_kdf_ak : (DY.KdfExtract.kdfExtract s₀ i₀).AttackerKnows T := hinp_eq ▸ hinp_ak
  rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
    Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
  have hs₀_ak : s₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv s₀ i₀ hreach hinp_kdf_ak with
      ⟨hs₀_ak, _⟩ | h01 | h02 | hwr1 | ⟨b1, hwr2⟩
    · exact hs₀_ak
    · rw [h01] at hi₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hi₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hi₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hi₀_sh)
    · rw [h02] at hi₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hi₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hi₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hi₀_sh)
    · rw [hwr1, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
      have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective hi₀_sh).2
      unfold DY.Libsignal.TripleRatchet.litByte at h2
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ h2)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;> {
        rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
          Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
        have h3 := (Symbolic.Swarm.CREF.TR.G1.concat_injective
          (Symbolic.Swarm.CREF.TR.G1.concat_injective hi₀_sh).2).2
        unfold DY.Libsignal.TripleRatchet.litByte at h3
        rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes, hpack_wire,
          Symbolic.Swarm.CREF.TR.RecvDecStep.shape_trWireMsg_tr] at h3
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_trWireMsg _ _ _ _ _ _ _ _ h3)
      }
  obtain ⟨prk₀, info₂₀, hprk₀_sh, hinfo₂₀_sh, hs₀_eq⟩ :=
    Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hs₀_sh
  have hs₀_kdf_ak : (DY.KdfExtract.kdfExtract prk₀ info₂₀).AttackerKnows T := hs₀_eq ▸ hs₀_ak
  rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
    Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
  have hprk₀_ak : prk₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv prk₀ info₂₀ hreach hs₀_kdf_ak with
      ⟨hprk₀_ak, _⟩ | h01 | h02 | hwr1 | ⟨b1, hwr2⟩
    · exact hprk₀_ak
    · rw [h01] at hinfo₂₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hinfo₂₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hinfo₂₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hinfo₂₀_sh)
    · rw [h02] at hinfo₂₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hinfo₂₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hinfo₂₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hinfo₂₀_sh)
    · rw [hwr1, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
      have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2
      unfold DY.Libsignal.TripleRatchet.litByte at h2
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ h2)
    · have hwmk_sh : (gamma' interp S g (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")).shape =
          DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys" :=
        Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes interp S g _
      have hpq_sh : (gamma' interp S g DY.Libsignal.PQXDH.pqxdhLabel).shape =
          DY.Libsignal.PQXDH.pqxdhLabel :=
        Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes interp S g _
      rcases hwr2 with hwr2 | hwr2 | hwr2
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
          Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective
          (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        have hwr_sh : (gamma' interp S g (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")).shape =
            DY.Libsignal.TripleRatchet.lit "WhisperRatchet" :=
          Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes interp S g _
        rw [hwr_sh, hwmk_sh] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.lit_whisperRatchet_ne_whisperMessageKeys h2)
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
          Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective
          (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        rw [hpq_sh, hwmk_sh] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.pqxdhLabel_ne_whisperMessageKeys h2)
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr,
          Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective
          (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        rw [hpq_sh, hwmk_sh] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.pqxdhLabel_ne_whisperMessageKeys h2)
  obtain ⟨salt₀, seed₀, hsalt₀_sh, hseed₀_sh, hprk₀_eq⟩ :=
    Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hprk₀_sh
  have hprk₀_kdf_ak : (DY.KdfExtract.kdfExtract salt₀ seed₀).AttackerKnows T := hprk₀_eq ▸ hprk₀_ak
  have hseed₁_sh : (gamma' interp S g seed₁).shape =
      DY.KdfExtract.kdfExtract (gamma' interp S g ck₁).shape
        (gamma' interp S g (DY.Libsignal.TripleRatchet.litByte 0x01)).shape := by
    rw [hseed₁, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_kdfExtract_tr]
  have h0_ak : salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv salt₀ seed₀ hreach hprk₀_kdf_ak with
      hboth | h01 | h02 | hwr1 | ⟨b1, hwr2⟩
    · exact hboth
    · rw [h01, hseed₁_sh] at hseed₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hseed₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hseed₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_kdfExtract _ _ _ hseed₀_sh)
    · rw [h02, hseed₁_sh] at hseed₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hseed₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hseed₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_kdfExtract _ _ _ hseed₀_sh)
    · rw [hwr1, hseed₁_sh, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hseed₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.concat_ne_kdfExtract _ _ _ _ hseed₀_sh)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;> {
        rw [hwr2, hseed₁_sh, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hseed₀_sh
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.concat_ne_kdfExtract _ _ _ _ hseed₀_sh)
      }
  exact ⟨salt₀, seed₀, h0_ak.1, h0_ak.2, hsalt₀_sh, hseed₀_sh⟩

private def bobKemShareKg (pqskTerm ct : DY.Bytes) : DY.Bytes :=
  (errToOption (DY.PQKem.kemDecap pqskTerm ct)).getD (DY.PQKem.kemRejKey pqskTerm ct)

private theorem kemLeaf_bobKemShareKg (pqskTerm ct : DY.Bytes) :
    Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf (bobKemShareKg pqskTerm ct) := by
  unfold bobKemShareKg
  cases hd : errToOption (DY.PQKem.kemDecap pqskTerm ct) with
  | none => exact .inr ⟨pqskTerm, ct, rfl⟩
  | some ss =>
    obtain ⟨e, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd
    exact .inl ⟨DY.PQKem.kemPk pqskTerm, e, rfl⟩

private def BobPreKeyIkmKg (pqskTerm : DY.Bytes) (opkTerm? : Option DY.Bytes)
    (x : PreKeyRepKg) (ikm : DY.Bytes) : Prop :=
  ikm = pqxdhIkm
    (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x.ek (randTerm 5 32))
    (agree x.ek (randTerm 10 32))
    (opkTerm?.map (agree x.ek ·))
    (bobKemShareKg pqskTerm x.ct)

private def LoggedOrBobIkmRkKg (T : ExecTrace) (pqskTerm : DY.Bytes)
    (opkTerm? : Option DY.Bytes) (x : PreKeyRepKg) (c : Bool) (ikm : DY.Bytes) : Prop :=
  Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk T c ikm ∨
    (c = true ∧ BobPreKeyIkmKg pqskTerm opkTerm? x ikm)

private theorem runTraceN_at?_2 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    (setupTraceN_bob_layout ks hwf).2.2.1

private theorem runTraceN_at?_7 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    (setupTraceN_bob_layout ks hwf).2.2.2.2.2.1

private theorem runTraceN_at?_9 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 9 = some (StE ks.bob { kind := .identity, sk := randTerm 5 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.1

private theorem runTraceN_at?_13 {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step) :
    (runTraceN ks ss).at? 13 = some (StE ks.bob { kind := .signedPrekey, sk := randTerm 10 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.1

private theorem runTraceN_at?_opk {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (ss : List Step)
    {oidx : Nat} (hoidx : oidx < ks.nB) :
    (runTraceN ks ss).at? (24 + 10 * oidx) =
      some (StE ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * oidx) 32 }) :=
  trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
    ((setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.2 oidx hoidx).2.1

private theorem ikAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    Symbolic.Swarm.CREF.TR.G1.Spine.IkAt (runTraceN ks ss) 5 := by
  obtain ⟨t, _, hsk, hik⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_9 hwf ss)
  have ht : 5 = t := Symbolic.Swarm.CREF.TR.G1.Spine.randTerm32_injective hsk
  exact ht ▸ hik

private theorem spkAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpkAt (runTraceN ks ss) 10 := by
  obtain ⟨t, _, hsk, hspk⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_13 hwf ss)
  have ht : 10 = t := Symbolic.Swarm.CREF.TR.G1.Spine.randTerm32_injective hsk
  exact ht ▸ hspk

private theorem opkAt_bob_runTraceN {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {oidx : Nat} (hoidx : oidx < ks.nB) :
    Symbolic.Swarm.CREF.TR.G1.Spine.OpkAt (runTraceN ks ss) (22 + 10 * oidx) := by
  obtain ⟨t, _, hsk, hopk⟩ := pqSkAt_of_runTraceN_at? hnc (runTraceN_at?_opk hwf ss hoidx)
  have ht : 22 + 10 * oidx = t := Symbolic.Swarm.CREF.TR.G1.Spine.randTerm32_injective hsk
  exact ht ▸ hopk

private theorem pqpk_attackerKnows_of_bobPqskTerm? {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (ss : List Step) {kid : BitVec 32} {pqskTerm : DY.Bytes}
    (hpq : bobPqskTerm? ks kid = some pqskTerm) :
    (∃ t, pqskTerm = randTerm t 64) ∧
    (DY.PQKem.kemPk pqskTerm).AttackerKnows (runTraceN ks ss) := by
  rcases bobPqskTerm?_eq_some_iff.mp hpq with ⟨_, rfl⟩ | ⟨hge, hle, rfl⟩
  · have hnet := trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
      (setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨⟨16, rfl⟩, Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network hnet⟩
  · have hidx : kid.toNat - 2 < ks.nB := by omega
    have hnet := trace_at?_of_le (runSteps_le_kg ss (setupTraceN ks))
      ((setupTraceN_bob_layout ks hwf).2.2.2.2.2.2.2.2.2.2.2.2 (kid.toNat - 2) hidx).2.2.2.2
    exact ⟨⟨26 + 10 * (kid.toNat - 2), rfl⟩,
      Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network hnet⟩

private theorem bobPreKeyIkmKg_roleHoles {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ss : List Step} (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} {m : DY.Bytes} (hm : BobPreKeyIkmKg pqskTerm opkTerm? x m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss_k : DY.Bytes),
      m = pqxdhIkm a b e d ss_k ∧
      Symbolic.Swarm.CREF.TR.G1.Spine.IkmRoleHoles
        (Symbolic.Swarm.CREF.TR.G1.Spine.IkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.SpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.OpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.EkAt (runTraceN ks ss)) true a b e d ∧
      Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss_k := by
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
    exact ⟨DY.X25519.normalizeX25519Key x.ek, 22 + 10 * oidx, rfl,
      opkAt_bob_runTraceN hwf hnc hoidx⟩

private theorem loggedOrBobIkmRkKg_roleHoles {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ss : List Step} (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg} {c : Bool} {m : DY.Bytes}
    (h : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x c m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss_k : DY.Bytes),
      m = pqxdhIkm a b e d ss_k ∧
      Symbolic.Swarm.CREF.TR.G1.Spine.IkmRoleHoles
        (Symbolic.Swarm.CREF.TR.G1.Spine.IkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.SpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.OpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.EkAt (runTraceN ks ss)) c a b e d ∧
      Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss_k := by
  rcases h with hlog | ⟨rfl, hbob⟩
  · exact Symbolic.Swarm.CREF.TR.G1.Spine.loggedIkmRk_roleHoles hlog
  · exact bobPreKeyIkmKg_roleHoles hwf hnc hopk_valid hbob

private theorem spineRk_bobChainKg_ckOut {T : ExecTrace} {pqskTerm : DY.Bytes}
    {opkTerm? : Option DY.Bytes} {x : PreKeyRepKg} {msg₀ : TRSignalMsg}
    (j : Nat) (b : Bool) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) false
      (Symbolic.Swarm.CREF.CliPure.ckOut b
        (DY.Libsignal.TripleRatchet.chainKeyAt
          (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x).rk msg₀.ratchetKey
            (randTerm 10 32)).2 j)) := by
  let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
  have hB : LoggedOrBobIkmRkKg T pqskTerm opkTerm? x true
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32))
        (opkTerm?.map (agree x.ek ·)) (bobKemShareKg pqskTerm x.ct)) :=
    Or.inr ⟨rfl, rfl⟩
  have hrk0 : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x)
      true keys.rk :=
    .hsRk hB
  have htop0 : Symbolic.Swarm.CREF.TR.G1.Spine.TopDhSecret keys.rk
      (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32))) 10 :=
    Symbolic.Swarm.CREF.TR.G1.Spine.topDhSecret_pqxdh
      (pk' := DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32))) (t := 10)
  have hh : Symbolic.Swarm.CREF.TR.G1.Spine.RkHole true keys.rk
      (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg₀.ratchetKey) (randTerm 10 32)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rkHole_true_intro htop0
  have hck : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x)
      false (createChain keys.rk msg₀.ratchetKey (randTerm 10 32)).2 :=
    .rkStep2 hrk0 hh
  exact Symbolic.Swarm.CREF.CliPure.spineRk_ckOut b
    (Symbolic.Swarm.CREF.CliPure.spineRk_chainKeyAt hck j)

private theorem spineRk_bobSeedKg {T : ExecTrace} {pqskTerm : DY.Bytes}
    {opkTerm? : Option DY.Bytes} {x : PreKeyRepKg} {msg₀ : TRSignalMsg}
    {seed' : DY.Bytes} {c' : RecvChain}
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed', c')) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) false
      seed' := by
  have hck := spineRk_bobChainKg_ckOut (T := T) (pqskTerm := pqskTerm) (opkTerm? := opkTerm?)
    (x := x) (msg₀ := msg₀) 0 false
  exact (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_consumeMessageKey hck hcmk).1

unseal DY.Bytes in
private theorem kemLeaf_ne_concat_kg {ss l r : DY.Bytes}
    (hss : Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss) :
    ss ≠ DY.Concat.concat l r := by
  intro h
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.Concat.Concat.SubF) h
  have hsome : DY.Bytes.view? (DY.Concat.concat l r) DY.Concat.Concat.SubF =
      some { lhs := l, rhs := r } :=
    DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) { lhs := l, rhs := r }
  rcases hss with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩
  · rw [Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_snd_eq_pack] at hv
    have hnone : DY.Bytes.view?
        (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack)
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

private theorem pqxdhIkm_kemLeaf_eq_kg {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes}
    {d₁ d₂ : Option DY.Bytes}
    (hss₁ : Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss₁)
    (hss₂ : Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) : ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have h' := (Symbolic.Swarm.CREF.TR.G1.concat_injective
    (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective h).2).2).2).2
  cases d₁ <;> cases d₂ <;> dsimp only at h'
  · exact h'
  · exact absurd h' (kemLeaf_ne_concat_kg hss₁)
  · exact absurd h'.symm (kemLeaf_ne_concat_kg hss₂)
  · exact (Symbolic.Swarm.CREF.TR.G1.concat_injective h').2

private theorem pqxdhKdf_rk_inj_kg {m₁ m₂ : DY.Bytes}
    (h : (pqxdhKdf m₁).rk = (pqxdhKdf m₂).rk) : m₁ = m₂ := by
  unfold pqxdhKdf at h; dsimp only at h
  exact (Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective
    (Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective h).1).2

private theorem aliceDone_kemSS_of_loggedIkmRk_kg
    {T : ExecTrace} (hinv : Symbolic.Swarm.COMPOSED.CompInv.SpqrInv T)
    {ikm : DY.Bytes} (hlog : Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk T false ikm) :
    ∃ (t : Nat) (a₀ b₀ : Participant) (ikA₀ ikB₀ spk₀ pqpk₀ : DY.Bytes)
      (opk₀ : Option DY.Bytes) (ek₀ ct₀ : DY.Bytes) (keys₀ : HandshakeKeys)
      (a₁ b₁ e₁ : DY.Bytes) (d₁ : Option DY.Bytes),
      Symbolic.Swarm.COMPOSED.CompInv.AliceSlot T t ∧
      T.EventLoggedAt
        (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5) ∧
      Symbolic.Swarm.CREF.TR.G1.Spine.IkmRoleHoles
        (Symbolic.Swarm.CREF.TR.G1.Spine.IkAt T) (Symbolic.Swarm.CREF.TR.G1.Spine.SpkAt T)
        (Symbolic.Swarm.CREF.TR.G1.Spine.OpkAt T) (Symbolic.Swarm.CREF.TR.G1.Spine.EkAt T)
        false a₁ b₁ e₁ d₁ ∧
      ikm = pqxdhIkm a₁ b₁ e₁ d₁ (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by
  unfold Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk
    Symbolic.Swarm.CREF.TR.G1.Spine.LoggedPQEv at hlog
  rcases hlog with ⟨ev, ⟨j, e, hat, rfl⟩, hdone⟩
  cases hev : e.ev
  all_goals rw [hev] at hdone
  case AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ =>
    dsimp only [Symbolic.Swarm.CREF.TR.G1.Spine.DoneIkmRk,
      Symbolic.Swarm.CREF.TR.G1.Spine.CtKeysIkmR] at hdone
    obtain ⟨pk', ent', a₁, b₁, e₁, d₁, _, hikm₁, hkeys₁, hroles₁⟩ := hdone
    have hevA : T.EventLoggedAt
        (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) j := by
      rw [DY.Trace.EventLoggedAt_eq_1]
      cases e; dsimp only at hev; subst hev; exact hat
    obtain ⟨t, sA, rfl, hs, -, -, -, hag, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hevA
    have hkeys₂ : ∃ (a₂ b₂ e₂ : DY.Bytes) (d₂ : Option DY.Bytes),
        keys₀ = pqxdhKdf (pqxdhIkm a₂ b₂ e₂ d₂ (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2) := by
      rcases hk : DY.PQKem.kemEncap pqpk₀
          (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32) with ⟨c₀, s₀⟩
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

private theorem bobSide_kemSS_of_loggedOrBobIkmRk_kg
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg}
    (hinv : Symbolic.Swarm.COMPOSED.CompInv.SpqrInv (runTraceN ks ss))
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss))
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx,
      (runTraceN ks ss).EventLoggedAt
        (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceN ks ss))
    {ikm : DY.Bytes} (hB : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x true ikm) :
    ∃ (a₂ b₂ e₂ : DY.Bytes) (d₂ : Option DY.Bytes) (ss₂ : DY.Bytes),
      Symbolic.Swarm.CREF.TR.G1.Spine.IkmRoleHoles
        (Symbolic.Swarm.CREF.TR.G1.Spine.IkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.SpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.OpkAt (runTraceN ks ss))
        (Symbolic.Swarm.CREF.TR.G1.Spine.EkAt (runTraceN ks ss)) true a₂ b₂ e₂ d₂ ∧
      Symbolic.Swarm.CREF.TR.G1.ShapeModKem.KemLeaf ss₂ ∧
      ikm = pqxdhIkm a₂ b₂ e₂ d₂ ss₂ ∧
      ((∃ pk₂ ent₂, ss₂ = (DY.PQKem.kemEncap pk₂ ent₂).2 ∧
          (ent₂.AttackerKnows (runTraceN ks ss) ∨
            (DY.PQKem.kemEncap pk₂ ent₂).1.AttackerKnows (runTraceN ks ss))) ∨
        (∃ sk₂ ct₂, ss₂ = DY.PQKem.kemRejKey sk₂ ct₂)) := by
  rcases hB with hlog | ⟨_, hbob⟩
  · unfold Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk
      Symbolic.Swarm.CREF.TR.G1.Spine.LoggedPQEv at hlog
    rcases hlog with ⟨ev, ⟨j, e, hat, rfl⟩, hdone⟩
    cases hev : e.ev
    all_goals rw [hev] at hdone
    case BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁ =>
      dsimp only [Symbolic.Swarm.CREF.TR.G1.Spine.DoneIkmRk,
        Symbolic.Swarm.CREF.TR.G1.Spine.CtKeysIkmR] at hdone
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
        exact ⟨a₂, b₂, e₂, d₂, ss₂, hroles₂, hleaf₂, hikm₂,
          .inl ⟨DY.PQKem.kemPk pqsk, ent₂, hss₂_eq, Or.inr hct_ak⟩⟩
    all_goals cases hdone
  · obtain ⟨a₂, b₂, e₂, d₂, ss₂, hikm₂, hroles₂, hleaf₂⟩ :=
      bobPreKeyIkmKg_roleHoles hwf hnc hopk_valid hbob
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
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {T : ExecTrace}
    (hinv : Symbolic.Swarm.COMPOSED.CompInv.SpqrInv T)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows T →
      e.AttackerKnows T ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    {t : Nat} {a₀ b₀ : Participant} {ikA₀ ikB₀ spk₀ pqpk₀ : DY.Bytes}
    {opk₀ : Option DY.Bytes} {ek₀ ct₀ : DY.Bytes} {keys₀ : HandshakeKeys}
    {ss₂ : DY.Bytes}
    (hs : Symbolic.Swarm.COMPOSED.CompInv.AliceSlot T t)
    (hevA : T.EventLoggedAt
      (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5))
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
    rw [(Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g (randTerm (t + 1) 32)
      hsz).mpr rfl] at he_sh
    have hent_eq : ent₂ = randTerm (t + 1) 32 :=
      (Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g ent₂ hsz).mp he_sh
    subst hent_eq
    have hnot_pub := Symbolic.Swarm.COMPOSED.CompInv.not_pub_coins_of_spqrInv hinv hs
    have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
    rw [hrnd] at hnot_pub
    rcases hB_ak with hent_ak | hct_ak
    · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak)
        hnot_pub
    · rcases henc_inv pk₂ (randTerm (t + 1) 32) hct_ak with hent_ak |
        ⟨t', a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hevA', rfl, hr_eq⟩
      · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak)
          hnot_pub
      · have ht_eq : t = t' := by
          have := Symbolic.Swarm.CREF.TR.G1.Spine.randTerm32_injective hr_eq; omega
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
    {x : PreKeyRepKg}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceN ks ss) →
      e.AttackerKnows (runTraceN ks ss) ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        (runTraceN ks ss).EventLoggedAt
          (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx,
      (runTraceN ks ss).EventLoggedAt
        (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceN ks ss))
    {a b e : DY.Bytes} {d : Option DY.Bytes} {ss₁ ss₂ : DY.Bytes}
    (hA : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x false (pqxdhIkm a b e d ss₁))
    (hB : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x true (pqxdhIkm a b e d ss₂))
    (hsh : (gamma' interp S g ss₁).shape = (gamma' interp S g ss₂).shape) :
    ss₁ = ss₂ := by
  have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (runTraceN ks ss) hreach
  have hA_log : Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm a b e d ss₁) := by
    rcases hA with hlog | ⟨hfalse, _⟩
    · exact hlog
    · cases hfalse
  obtain ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁,
    hs, hevA, hroles₁, hikm₁⟩ := aliceDone_kemSS_of_loggedIkmRk_kg hinv hA_log
  obtain ⟨a₂, b₂, e₂, d₂, ss₂', hroles₂, hleaf₂, hikm₂, hB_ss⟩ :=
    bobSide_kemSS_of_loggedOrBobIkmRk_kg hwf hnc hopk_valid hinv hx_ct_ak hbob_ct_ak hB
  unfold pqxdhIkm at hikm₁ hikm₂
  have htail₁ := (Symbolic.Swarm.CREF.TR.G1.concat_injective
    (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective hikm₁).2).2).2).2
  have htail₂ := (Symbolic.Swarm.CREF.TR.G1.concat_injective
    (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective hikm₂).2).2).2).2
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
        have hss₁ := (Symbolic.Swarm.CREF.TR.G1.concat_injective htail₁).2
        have hss₂ := (Symbolic.Swarm.CREF.TR.G1.concat_injective htail₂).2
        rw [hss₁, hss₂] at hsh ⊢
        exact aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs) hB_ss hsh
  | none =>
    cases d₁ <;> cases d₂ <;> dsimp only at htail₁ htail₂
    · rw [htail₁, htail₂] at hsh ⊢
      exact aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs) hB_ss hsh
    · rw [htail₁, htail₂] at hsh
      exact absurd hsh (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g
        (.inl ⟨_, _, rfl⟩))
    · rw [htail₁, htail₂] at hsh
      exact absurd hsh.symm (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g
        hleaf₂)
    · rename_i x₁ x₂
      rw [htail₁, htail₂] at hsh ⊢
      obtain ⟨hx_sh, hss_sh⟩ :=
        Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_concat_inj interp S g hsh
      have hss_eq := aliceBob_kemLeaf_eq_kg interp S g hinv henc_inv hs hevA (halice_len32 t hs)
        hB_ss hss_sh
      obtain ⟨pk₁', t_ek, rfl, hek⟩ := hroles₁.2.2.2 x₁ rfl
      obtain ⟨pk₂', t_opk, rfl, hopk⟩ := hroles₂.2.2.2 x₂ rfl
      have hne_t : t_ek ≠ t_opk := fun h =>
        Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false (runTraceN ks ss) t_ek hek (h ▸ hopk)
      have hx_eq := Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_dh_randTerm32_shape_eq_of_ne
        interp S g pk₁' pk₂' t_ek t_opk hne_t hx_sh
      rw [hx_eq, hss_eq]

private theorem oppParity_of_spineRk_bobKg
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x : PreKeyRepKg}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {b' c' : Bool} {u' v' : DY.Bytes}
    (hu' : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) b' u')
    (hv' : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) c' v')
    (hsh : (gamma' interp S g u').shape = (gamma' interp S g v').shape)
    (hp : (b' ^^ c') = true) :
    u' = v' :=
  Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_shape_eq_of_spineRk interp S g
    (Symbolic.Swarm.CREF.TR.G1.Spine.ikAt_spkAt_false (runTraceN ks ss))
    (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_ikAt_false (runTraceN ks ss))
    (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_spkAt_false (runTraceN ks ss))
    (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false (runTraceN ks ss))
    (fun _ _ => loggedOrBobIkmRkKg_roleHoles hwf hnc hopk_valid)
    (fun c₁ c₂ _ _ _ _ ss₁ ss₂ _ hB₁ hB₂ hc hss_sh => by
      have henc : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceN ks ss) →
          e.AttackerKnows (runTraceN ks ss) ∨
          ∃ t a b ikA ikB spk pqpk opk ek ct keys,
            (runTraceN ks ss).EventLoggedAt
              (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
            pk = pqpk ∧ e = randTerm (t + 1) 32 :=
        fun _ _ => Symbolic.Swarm.CREF.TR.G1.Spine.kemEncap_fst_attackerKnows_inv hreach
      have hbob : ∀ b a ikB ikA spk pqpk opk ek ct keys idx,
          (runTraceN ks ss).EventLoggedAt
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
private instance subTrWire0Kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (DY.Libsignal.Composed.Refinement.concretizeTrWire g)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [DY.Libsignal.Composed.Refinement.concretizeAll,
      DY.Libsignal.Composed.Refinement.allFuns, DY.Libsignal.Composed.Refinement.trWireFuns,
      DY.Bytes.PartialFunction.combine_eq]; rfl⟩

private theorem gamma_trWireMsg_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) :
    gamma interp S g (DY.TrWire.trWireMsg v rk c pc ct pq ev) =
      DY.Libsignal.Refinement.trWireBytes
        (g.addr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) ev
        ⟨v.toNat, gamma interp S g rk, c.toNat, pc.toNat, gamma interp S g ct⟩
        (gamma interp S g pq) := by
  unfold DY.TrWire.trWireMsg gamma gamma'
  show (((⟨v, rk, c, pc, ct, pq, ev⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack).rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeTrWire g)
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
  rfl

private theorem parseTrSignalMsg_concat_trWireMsg_kg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) (mac : DY.Bytes)
    (hmac : mac.length = DY.Trunc.trunc8Length) :
    let wire := DY.TrWire.trWireMsg v rk c pc ct pq ev
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (DY.Concat.concat wire mac) =
      some { wire := wire, mac := mac, version := v % 16, ratchetKey := rk,
             counter := c, ciphertext := ct, pqRatchet := pq } := by
  intro wire; unfold DY.Libsignal.TripleRatchet.parseTrSignalMsg
  have hlen : (DY.Concat.concat wire mac).length - DY.Trunc.trunc8Length = wire.length := by
    rw [DY.Concat.length_concat, hmac]; omega
  rw [hlen, DY.Concat.split_concat]
  simp [Bind.bind, Pure.pure, wire, DY.TrWire.trWireMsgFields?_trWireMsg]

private theorem rpkKg_exists_trWire_rep_with_pqTerm
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : HwBytes) (parsed : SignalMessage)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (rk_term ct_term pq_term : DY.Bytes)
    (hrk_knows : rk_term.AttackerKnows T)
    (hct_knows : ct_term.AttackerKnows T)
    (hpq_knows : pq_term.AttackerKnows T)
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
      ∀ (mac_term : DY.Bytes),
        mac_term.AttackerKnows T →
        mac_term.length = DY.Trunc.trunc8Length →
        gamma interp S g mac_term = b.drop (b.length - 8) →
        DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg mac_term = false →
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
        DY.Libsignal.TripleRatchet.parseTrSignalMsg t' = some msg' ∧
        msg'.version.toNat = parsed.messageVersion.toNat ∧
        msg'.ratchetKey = rk_term ∧
        msg'.counter.toNat = parsed.counter.toNat ∧
        msg'.ciphertext = ct_term ∧
        msg'.pqRatchet = pq_term := by
  obtain ⟨v, f, mac, hv_ne, hb, hmac_len, _, hv4, _, _, _,
          hver_m, hrk_m, hctr_m, hpc_m, hct_m⟩ :=
    DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform b parsed hTryFrom
  refine ⟨v, ?_⟩
  intro wire'
  have hwire_knows : wire'.AttackerKnows T :=
    DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _ hrk_knows hct_knows hpq_knows
  have hrk_f : gamma interp S g rk_term = f.ratchetKey := hrk_gamma.trans hrk_m
  have hct_f : gamma interp S g ct_term = f.ciphertext := hct_gamma.trans hct_m
  have hf_eq :
      (⟨(UInt8.ofBitVec parsed.messageVersion).toNat, gamma interp S g rk_term,
        (UInt32.ofBitVec parsed.counter).toNat, (UInt32.ofBitVec parsed.previousCounter).toNat,
        gamma interp S g ct_term⟩ : DY.Libsignal.Refinement.WireFields) = f := by
    cases f
    simp only [UInt8.toNat_ofBitVec, UInt32.toNat_ofBitVec]
    dsimp only at hver_m hrk_f hctr_m hpc_m hct_f
    rw [hver_m, hrk_f, hctr_m, hpc_m, hct_f]
  have hwire_gamma : gamma interp S g wire' =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    dsimp only [wire']
    rw [gamma_trWireMsg_kg, hf_eq]
  have hb_inst : b = DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f
      (gamma interp S g pq_term) ++ mac :=
    hb (g.addr wire') (gamma interp S g pq_term)
  have hmac_len8 : mac.length = 8 := hmac_len
  have htake : b.take (b.length - 8) =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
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
  have ht'_knows : t'.AttackerKnows T :=
    DY.Concat.attacker_knows_concat _ _ _ hwire_knows hmac_knows
  have ht'_gamma : gamma interp S g t' = b := by
    dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.gamma_concat, hmac_gamma, ← hb_split]
  have hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg t' = some msg' :=
    parseTrSignalMsg_concat_trWireMsg_kg
      (UInt8.ofBitVec parsed.messageVersion) rk_term (UInt32.ofBitVec parsed.counter)
      (UInt32.ofBitVec parsed.previousCounter) ct_term pq_term v mac_term hmac_sym_len
  have hver_eq : msg'.version.toNat = parsed.messageVersion.toNat := by
    dsimp only [msg']
    rw [UInt8.toNat_mod, UInt8.toNat_ofBitVec]
    change parsed.messageVersion.toNat % 16 = parsed.messageVersion.toNat
    omega
  exact ⟨ht'_knows, ht'_gamma, hparse, hver_eq, rfl, UInt32.toNat_ofBitVec, rfl, rfl⟩

private theorem rpkKg_forged_exactRep_of_ek
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c'_orig : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x')
    (hx' : x' ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g (runTraceN ks ss) b)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x'.msg = some msg')
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'_orig))
    (hspqr' : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    {ek_x : DY.Bytes} {c0 : RecvChain} {st0 salt0 seed0 : DY.Bytes}
    (hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss))
    (hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek)
    (hek_x_can : DY.Libsignal.PQXDH.isCanonicalKey ek_x = true)
    (hcmk0 : consumeMessageKey
      (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩) msg')
      msg'.counter = some (seed0, c0))
    (hspqr0 : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (st0, salt0))
    (hseed_x_ak : seed0.AttackerKnows (runTraceN ks ss)) :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c' : RecvChain)
      (spqr' salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks S g (runTraceN ks ss) b ∧
      DY.Libsignal.PQXDH.isCanonicalKey x.ek = true ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        DY.Libsignal.TripleRatchet.spqrB2A) msg.pqRatchet (preKeySpqrIndex q) = some (spqr', salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire ∧
      errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interp S g m = pt := by
  let tr := runTraceN ks ss
  have hx'_mem := hx'
  obtain ⟨_, hct_ak, hmsg_ak,
    ⟨p₁, hp₁, hbase₁, hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
    p₀, hp₀, ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩ := hx'
  cases hc.parse_eq.symm.trans hp₁
  cases hc.parse_eq.symm.trans hp₀
  rw [hparse] at hparse₀; injection hparse₀ with hmsg₀_eq; subst hmsg₀_eq
  let x₀ : PreKeyRepKg := ⟨ek_x, x'.ct, x'.msg⟩
  have hx₀ : x₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g tr b :=
    ⟨hek_x_ak, hct_ak, hmsg_ak,
      ⟨q, hc.parse_eq, by dsimp [x₀]; rw [hek_x_gam]; exact hbase₁,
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
  let pqSalt := DY.Libsignal.Composed.Refinement.litOf (gamma interp S g salt')
  let m := DY.Libsignal.Composed.Refinement.litOf pt
  let ct_term := DY.SymEnc.symEnc (trMsgKeys pqSalt seed0).cipherKey
    (trMsgKeys pqSalt seed0).iv m
  have hpqSalt_ak : pqSalt.AttackerKnows tr := Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf _ _
  have hpqSalt_gam : gamma interp S g pqSalt = gamma interp S g salt' :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g _
  have hseed_eq_gam : gamma interp S g seed0 = gamma interp S g seed' :=
    hseed0_g.trans hseed'_g.symm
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
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn
      (DY.Concat.attacker_knows_concat _ _ _ hck_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hiv_kn : (trMsgKeys pqSalt seed0).iv.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn
      (DY.Concat.attacker_knows_concat _ _ _ hmk_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hct_kn : ct_term.AttackerKnows tr :=
    DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn
      (Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf pt _)
  have hwire'_kn : msg'.wire.AttackerKnows tr :=
    (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).2
  obtain ⟨tw₀, _, _, hpack, hrk_eq, _, hpq_eq⟩ :=
    Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_unpack_c hparse
  have hpack_wire : msg'.wire = DY.TrWire.trWireMsg tw₀.version tw₀.senderRatchetKey
      tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation := hpack
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args tw₀.version tw₀.senderRatchetKey
    tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation tr
    (hpack_wire ▸ hwire'_kn)
  have hck_len : (gamma interp S g (trMsgKeys salt' seed').cipherKey).length = 32 := by
    unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hmac
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr]
    exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hiv_len32 : (gamma interp S g (trMsgKeys salt' seed').iv).length = 32 := by
    unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock3 DY.Libsignal.TripleRatchet.hmac
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr]
    exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hiv_len : ((gamma interp S g (trMsgKeys salt' seed').iv).take 16).length = 16 := by
    rw [List.length_take, hiv_len32]; decide
  have hct_gam : gamma interp S g ct_term = q.inner.ciphertext := by
    rw [← hct₀]; dsimp only [ct_term, m]
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf,
      hck_gam, hiv_gam,
      hcontracts.1.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hdec_wire, Option.getD_some]
  obtain ⟨v, _, hwire_forged_kn, hwire_forged_take, _, _, hforged⟩ :=
    rpkKg_exists_trWire_rep_with_pqTerm interp S g tr q.message q.inner hc.tryFrom_ok
      msg'.ratchetKey ct_term msg'.pqRatchet (hrk_eq ▸ hargs₀.1) hct_kn (hpq_eq ▸ hargs₀.2.2) hrk₀ hct_gam
  let wire_forged := DY.TrWire.trWireMsg (UInt8.ofBitVec q.inner.messageVersion)
    msg'.ratchetKey (UInt32.ofBitVec q.inner.counter)
    (UInt32.ofBitVec q.inner.previousCounter) ct_term msg'.pqRatchet v
  let mac_forged := computeMac (trMsgKeys pqSalt seed0).macKey
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) wire_forged
  have hPeerK : (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))).AttackerKnows tr :=
    DY.Concat.attacker_knows_concat _ _ _ (DY.Literal.attacker_knows_literalToBytes _ _)
      (Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network (runTraceN_at?_2 hwf ss))
  have hMyK : (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))).AttackerKnows tr :=
    DY.Concat.attacker_knows_concat _ _ _ (DY.Literal.attacker_knows_literalToBytes _ _)
      (Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network (runTraceN_at?_7 hwf ss))
  have hmac_forged_kn : mac_forged.AttackerKnows tr :=
    DY.Trunc.attacker_knows_trunc8 _ _
      (DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hmk_kn
        (DY.Concat.attacker_knows_concat _ _ _ hPeerK
          (DY.Concat.attacker_knows_concat _ _ _ hMyK hwire_forged_kn)))
  have hmac_forged_len : mac_forged.length = DY.Trunc.trunc8Length :=
    Symbolic.Swarm.CREF.TR.G1.length_computeMac_tr _ _ _ _
  have hmac_forged_gam : gamma interp S g mac_forged = q.message.drop (q.message.length - 8) := by
    rw [← hm₀, ← hmac_T_gamma]; dsimp only [mac_forged]
    unfold computeMac DY.Libsignal.TripleRatchet.hmac
    rw [Symbolic.Swarm.CREF.TR.gamma_trunc8, Symbolic.Swarm.CREF.TR.gamma_trunc8,
      Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr, Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr,
      Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat,
      Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat,
      hmk_gam, hwire_forged_take.trans hw₀.symm]
  have hmac_forged_spqr : DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg mac_forged = false := by
    dsimp only [mac_forged, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8,
      DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg]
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
      DY.Libsignal.TripleRatchet.spqrB2A) msg_forged.pqRatchet (preKeySpqrIndex q) =
      some (st0, salt0) := hspqr0
  refine ⟨x, msg_forged, c0, st0, salt0, seed0, pqSalt, m, rfl,
    ⟨hek_x_ak, hct_ak, ht_forged_kn,
      ⟨q, hc.parse_eq, by dsimp [x]; rw [hek_x_gam]; exact hbase₁,
        hkyb₁, ht_forged_gam.symm, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      q, hc.parse_eq, ⟨msg_forged, hparse_forged, hwire_forged_take, hmac_forged_gam,
        hmac_forged_spqr, hct_gam, hrk₀, hpq₀, hctr_forged, hver_forged⟩⟩,
    hek_x_can, hparse_forged, hlow', hcmk_x, hspqr_x, hpqSalt_ak, rfl, ?_,
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g pt⟩
  dsimp only [msg_forged, ct_term]
  rw [DY.SymEnc.symDec_symEnc]; rfl

private theorem rpkKg_not_spineRk_keys_rk_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) :
    ¬ Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) false
      (bobHandshakeKeysKg pqskTerm opkTerm? x').rk := by
  intro hrk
  have hlog : Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_pqxdhKdf_rk_inv interp S g hrk
  obtain ⟨a, b, e, d, ss_k, hm, hroles, _⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.loggedIkmRk_roleHoles hlog
  have hb : agree x'.ek (randTerm 5 32) = b := by
    unfold pqxdhIkm at hm
    exact (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective hm).2).2).1
  obtain ⟨_, ⟨pk', t, hbdh, hek⟩, _, _⟩ := hroles
  have hikAt : Symbolic.Swarm.CREF.TR.G1.Spine.IkAt (runTraceN ks ss) 5 :=
    ikAt_bob_runTraceN hwf hnc
  have hdh : DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x'.ek) (randTerm 5 32) =
      DY.DiffieHellman.dh pk' (randTerm t 32) := by
    rw [← hbdh, ← hb]; rfl
  have hne_t : 5 ≠ t := fun h =>
    Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_ikAt_false _ t hek (h ▸ hikAt)
  have hek_dhPk := Symbolic.Swarm.CREF.G1bAux.dh_eq_dh_of_ne hne_t hdh
  rw [hek_dhPk] at hv
  dsimp only [DY.DiffieHellman.dhPk] at hv
  rw [DY.BytesView.view_pack] at hv; cases hv

private theorem rpkKg_not_spineRk_bobChain_ckOut_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (msg' : TRSignalMsg)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    (j : Nat) (b : Bool) :
    ¬ Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true
      (Symbolic.Swarm.CREF.CliPure.ckOut b
        (DY.Libsignal.TripleRatchet.chainKeyAt
          (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
            (randTerm 10 32)).2 j)) := by
  intro hsp
  have hsp_ck : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
          (randTerm 10 32)).2 j) := by
    cases b
    · exact hsp
    · exact Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfCk_snd_inv interp S g hsp
  have hsp_cc := Symbolic.Swarm.CREF.G1bAux.spineRk_of_chainKeyAt interp S g j hsp_ck
  obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g hsp_cc
  exact rpkKg_not_spineRk_keys_rk_of_view_none interp S g hwf hnc hv hrk

private theorem rpkKg_peel_bobQ_of_recvChainSpine
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (msg' : TRSignalMsg)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {c : RecvChain} (hc_sp : Symbolic.Swarm.CREF.TR.G1.RecvChainSpine (runTraceN ks ss) c)
    (b_u : Bool) {s₁ i₁ : DY.Bytes}
    (hQ : (∃ (j : Nat) (b : Bool),
      DY.KdfExtract.kdfExtract s₁ i₁ =
        Symbolic.Swarm.CREF.CliPure.ckOut b
          (DY.Libsignal.TripleRatchet.chainKeyAt
            (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
              (randTerm 10 32)).2 j)) ∨
      DY.KdfExtract.kdfExtract s₁ i₁ = (bobHandshakeKeysKg pqskTerm opkTerm? x').rk)
    (hu_c : DY.KdfExtract.kdfExtract s₁ i₁ = Symbolic.Swarm.CREF.CliPure.ckOut b_u c.chainKey) :
    s₁.AttackerKnows (runTraceN ks ss) ∧ i₁.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  rcases hc_sp with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ |
      ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j_u, hcj, _⟩
  · obtain ⟨p', st', i', j', hst', hcks, _⟩ := hH
    have hsp0 : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
        (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true
        (createChain rk' c.ratchetKey (randTerm t 32)).2 :=
      Symbolic.Swarm.CREF.G1bAux.spineRk_of_chainKeyAt interp S g j'
        (hcks ▸ (Symbolic.Swarm.CREF.TR.G1.Spine.spStateRk_of_trStoredAt
          (traceOkR_runTraceN hnc) hst').cks)
    have hsp_u := Symbolic.Swarm.CREF.CliPure.spineRk_ckOut b_u
      (Symbolic.Swarm.CREF.CliPure.spineRk_chainKeyAt hsp0 j_u)
    rw [← hcj] at hsp_u
    rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · rw [← hu_c, hv_eq] at hsp_u
      exact False.elim (rpkKg_not_spineRk_bobChain_ckOut_of_view_none interp S g hwf hnc msg'
        hv j_v b_v hsp_u)
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at heq
      have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [hrk_eq] at heq
      exact absurd heq (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at hu_c
    obtain ⟨s'', i'', hsplit, hs'', hi''⟩ :=
      Symbolic.Swarm.CREF.CliPure.ckOut_hkdfBlock2_split_of_ak hprk b_u j_u
    obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective (hu_c.trans hsplit)
    exact ⟨hs'', hi''⟩
  · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, Symbolic.Swarm.CREF.CliPure.pqxdhKdf_ck_eq,
        Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at heq
      have hroot := (Symbolic.Swarm.CREF.CliPure.ckOut_align heq).2.2
      have hlbl := (Symbolic.Swarm.CREF.CliPure.hkdfBlock2_inj hroot).2
      exact absurd hlbl.symm (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_pq interp S g)
    · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_c.symm.trans hv_eq)
      rw [hcj, Symbolic.Swarm.CREF.CliPure.pqxdhKdf_ck_eq] at heq
      have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [hrk_eq] at heq
      exact absurd heq (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

private theorem rpkKg_peel_bobQ_of_view_none
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {s₁ i₁ : DY.Bytes}
    (hu : (DY.KdfExtract.kdfExtract s₁ i₁).AttackerKnows (runTraceN ks ss))
    (hQ : (∃ (j : Nat) (b : Bool),
      DY.KdfExtract.kdfExtract s₁ i₁ =
        Symbolic.Swarm.CREF.CliPure.ckOut b
          (DY.Libsignal.TripleRatchet.chainKeyAt
            (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
              (randTerm 10 32)).2 j)) ∨
      DY.KdfExtract.kdfExtract s₁ i₁ = (bobHandshakeKeysKg pqskTerm opkTerm? x').rk)
    (h7 : ∀ b1, (gamma' interp S g (DY.Concat.concat b1
        (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel
          (DY.Libsignal.TripleRatchet.litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape) :
    s₁.AttackerKnows (runTraceN ks ss) ∧ i₁.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  obtain ⟨s', i', hu_eq, _, hi, hprov⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_outer interp S g hreach hu rfl
  obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective hu_eq.symm
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases hH with ⟨me, st, idx, hst, hu_eq | hu_eq | ⟨c, hc, hu_eq⟩⟩ |
        ⟨k, ses, pk, n, rIdx, src, hev⟩
    · obtain ⟨prk, hrk⟩ := Symbolic.Swarm.CREF.CliPure.stored_rk_form hreach hst
      rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_eq.symm.trans hv_eq)
        rw [hrk, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at heq
        exact absurd heq.symm (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
      · have heq := congrArg (fun t => (gamma' interp S g t).shape) (hu_eq.symm.trans hv_eq)
        have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
            (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
              (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
                (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
            DY.Libsignal.PQXDH.pqxdhLabel := rfl
        rw [hrk, hrk_eq] at heq
        exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock1_inj heq).2
          (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_pq interp S g)
    · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have hsp : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
            (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true st.cks :=
          (Symbolic.Swarm.CREF.TR.G1.Spine.spStateRk_of_trStoredAt
            (traceOkR_runTraceN hnc) hst).cks
        rw [← hu_eq, hv_eq] at hsp
        exact False.elim (rpkKg_not_spineRk_bobChain_ckOut_of_view_none interp S g hwf hnc msg'
          hv j_v b_v hsp)
      · obtain ⟨rk1, k, j_u, hcks, _⟩ :=
          Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst
        have heq : (gamma' interp S g (Symbolic.Swarm.CREF.CliPure.ckOut false
            (DY.Libsignal.TripleRatchet.chainKeyAt (createChain rk1 k st.dhs).2 j_u))).shape =
            (gamma' interp S g keys'.rk).shape := by
          have := hu_eq.symm.trans hv_eq
          rw [hcks] at this
          exact congrArg (fun t => (gamma' interp S g t).shape) this
        have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
            (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
              (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
                (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
            DY.Libsignal.PQXDH.pqxdhLabel := rfl
        rw [Symbolic.Swarm.CREF.CliPure.createChain_snd_eq, hrk_eq] at heq
        exact absurd heq (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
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
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none) :
    ∀ j : Nat,
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
          (randTerm 10 32)).2 j).AttackerKnows (runTraceN ks ss) →
      (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk msg'.ratchetKey
        (randTerm 10 32)).2.AttackerKnows (runTraceN ks ss)
  | 0, h => h
  | j + 1, h => by
    rw [Symbolic.Swarm.CREF.TR.G1.chainKeyAt_succ_eq_kdfCk_fst] at h
    have hstep := rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv h
      (.inl ⟨j + 1, false,
        (Symbolic.Swarm.CREF.TR.G1.chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩)
      (Symbolic.Swarm.CREF.TR.G1.Spine.no7_lit interp S g (ByteArray.mk #[2]))
    exact rpkKg_peel_chainKeyAt_of_view_none interp S g hwf hnc msg' hreach hv j hstep.1

private theorem rpkKg_peel_hmac_dh
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability) {rk pk sk : DY.Bytes}
    (h : (DY.KdfExtract.kdfExtract rk (DY.DiffieHellman.dh pk sk)).AttackerKnows T) :
    rk.AttackerKnows T ∧ (DY.DiffieHellman.dh pk sk).AttackerKnows T := by
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidProv_of_attackerKnows_reachable hreach h with
    ⟨hrk', hdk'⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
  · exact ⟨hrk', hdk'⟩
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_ne_dh interp S g _ _ _ _)
  · exact absurd (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_ne_dh interp S g _ _ _ _)

private theorem rpkKg_peel_hmac_pqxdhIkm
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (pk sk dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes)
    (h : (DY.KdfExtract.kdfExtract DY.Libsignal.TripleRatchet.zeroSalt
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
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
        (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).2).1
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_dh interp S g _ _ _)
  · exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
        (congrArg (fun t => (gamma' interp S g t).shape) heq.symm)).2).1
      (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_dh interp S g _ _ _)

private theorem rpkKg_agree_sk_ak_of_view_none {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability) {pk sk : DY.Bytes}
    (hv : (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = none)
    (h : (agree pk sk).AttackerKnows T) : sk.AttackerKnows T := by
  rcases Symbolic.Swarm.CREF.TR.G1.agree_attackerKnows_inv hreach h with hsk | ⟨s, hs, _⟩
  · exact hsk.2
  · rw [hs] at hv; dsimp only [DY.DiffieHellman.dhPk] at hv; rw [DY.BytesView.view_pack] at hv
    cases hv

private theorem rpkKg_pqxdhIkm_swap_ek_ak {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (dh1 pk sk1 sk2 : DY.Bytes) (opk : Option DY.Bytes) (ss_k ek_x : DY.Bytes)
    (hv : (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = none)
    (hek_x_ak : ek_x.AttackerKnows T)
    (hikm : (pqxdhIkm dh1 (agree pk sk1) (agree pk sk2) (opk.map (agree pk ·)) ss_k).AttackerKnows T) :
    (pqxdhIkm dh1 (agree ek_x sk1) (agree ek_x sk2) (opk.map (agree ek_x ·)) ss_k).AttackerKnows T := by
  obtain ⟨hdisc_ak, hk1⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.ak_split hikm
  obtain ⟨hdh1_ak, hk2⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.ak_split hk1
  obtain ⟨hdh2_ak, hk3⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.ak_split hk2
  obtain ⟨hdh3_ak, hR_ak⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.ak_split hk3
  have hsk1_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh2_ak
  have hsk2_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh3_ak
  have hek_x_key_ak := Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek_x_ak
  have hdh20_ak : (agree ek_x sk1).AttackerKnows T :=
    DY.DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak hsk1_ak
  have hdh30_ak : (agree ek_x sk2).AttackerKnows T :=
    DY.DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak hsk2_ak
  cases opk with
  | none =>
    exact Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdisc_ak
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh1_ak
        (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh20_ak
          (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh30_ak hR_ak)))
  | some o =>
    obtain ⟨hdh4_ak, hss_ak⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.ak_split hR_ak
    have ho_ak := rpkKg_agree_sk_ak_of_view_none hreach hv hdh4_ak
    have hdh40_ak : (agree ek_x o).AttackerKnows T :=
      DY.DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak ho_ak
    exact Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdisc_ak
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh1_ak
        (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh20_ak
          (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh30_ak
            (Symbolic.Swarm.CREF.TR.G1.Spine.ak_concat hdh40_ak hss_ak))))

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
    (DY.Libsignal.TripleRatchet.kdfCk
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk
          msg'.ratchetKey (randTerm 10 32)).2
        msg'.counter.toNat)).2.AttackerKnows (runTraceN ks ss) := by
  let T := runTraceN ks ss
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hseed_eq : seed' = DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2
        (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat))
      (DY.Libsignal.TripleRatchet.litByte 1) :=
    (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcmk).1
  have hseed_ak' : (DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2
        (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat))
      (DY.Libsignal.TripleRatchet.litByte 1)).AttackerKnows T := hseed_eq ▸ hseed_ak
  have hckj_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hseed_ak'
    (.inl ⟨msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat, true, rfl⟩)
    (Symbolic.Swarm.CREF.TR.G1.Spine.no7_lit interp S g (ByteArray.mk #[1]))).1
  have hcc_ak := rpkKg_peel_chainKeyAt_of_view_none interp S g hwf hnc msg' hreach hv
    (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat) hckj_ak
  have hrkd_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hcc_ak
    (.inl ⟨0, false, rfl⟩)
    (Symbolic.Swarm.CREF.TR.G1.Spine.no7_wr2 interp S g
      (DY.Libsignal.TripleRatchet.hkdfBlock1
        (DY.Libsignal.TripleRatchet.hmac keys'.rk
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")))).1
  have hrk_d_pair := rpkKg_peel_hmac_dh interp S g hreach hrkd_ak
  have hprk_ak := (rpkKg_peel_bobQ_of_view_none interp S g hwf hnc msg' hreach hv hrk_d_pair.1
    (.inr rfl) (Symbolic.Swarm.CREF.TR.G1.Spine.no7_x1 interp S g DY.Libsignal.PQXDH.pqxdhLabel)).1
  have hikm'_ak := rpkKg_peel_hmac_pqxdhIkm interp S g hreach
    (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32)
    (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
    (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct) hprk_ak
  have hikm0_ak := rpkKg_pqxdhIkm_swap_ek_ak hreach
    (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
    x'.ek (randTerm 5 32) (randTerm 10 32) opkTerm? (bobKemShareKg pqskTerm x'.ct)
    ek_x hv hek_x_ak hikm'_ak
  have hrk0_ak : (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock1
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _) hikm0_ak)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)
  have hcc0_ak : (createChain (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).rk
      msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock2
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac hrk0_ak hrk_d_pair.2)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)
  have hck0_ak := Symbolic.Swarm.CREF.TR.G1.attackerKnows_chainKeyAt_srk msg'.counter.toNat hcc0_ak
  exact Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac hck0_ak (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)

private theorem rpkKg_seed_ak_exactRep
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x')
    (hx' : x' ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g (runTraceN ks ss) b)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hseed_ak : seed'.AttackerKnows (runTraceN ks ss)) :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain)
      (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks S g (runTraceN ks ss) b ∧
      DY.Libsignal.PQXDH.isCanonicalKey x.ek = true ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        DY.Libsignal.TripleRatchet.spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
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
  have hek_canon : DY.X25519.leValue ((gamma interp S g x'.ek).map BitVec.toNat) <
      DY.X25519.p25519 := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.1
  have hek_notlow : DY.X25519.isLowOrderKey ((gamma interp S g x'.ek).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree (gamma interp S g x'.ek) := by
    rw [hek_g, hek_eq_drop]; exact ⟨hc.baseKey_ok.2.2.1, hc.baseKey_ok.2.2.2⟩
  cases hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF with
  | some s =>
    have hek_key : DY.X25519.normalizeX25519Key x'.ek = DY.DiffieHellman.dhPk s.sk := by
      have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF
        (DY.X25519.normalizeX25519Key x'.ek)
      rw [hv] at hpv; exact hpv.symm
    let ek_x := DY.X25519.normalizeX25519Key x'.ek
    have hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss) :=
      Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek'_ak
    have hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek :=
      Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
        hcontracts.2.2 x'.ek s.sk hek_key hek_canon hek_notlow.2
    have hdhPk_var : (DY.DiffieHellman.dhPk s.sk).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none _ _
    have hdhPk_norm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk s.sk) =
        DY.DiffieHellman.dhPk s.sk := by
      unfold DY.X25519.normalizeX25519Key; rw [hdhPk_var]
    have hek_x_can : DY.Libsignal.PQXDH.isCanonicalKey ek_x = true := by
      dsimp only [ek_x]; rw [hek_key]
      unfold DY.Libsignal.PQXDH.isCanonicalKey DY.Libsignal.PQXDH.x25519LowOrder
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
    let ek_x := DY.Libsignal.Composed.Refinement.litOf (gamma interp S g x'.ek)
    have hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss) :=
      Symbolic.Swarm.CREF.TR.RecvRep.knows_litOf _ _
    have hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek :=
      Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g _
    have hek_x_can : DY.Libsignal.PQXDH.isCanonicalKey ek_x = true :=
      Symbolic.Swarm.CREF.leaf_isCanonicalKey_litOf _ hek_notlow.1
    have hseed0_ak := rpkKg_peel_seed_to_seed0_of_view_none interp S g hwf hnc hreach hcmk hv
      hseed_ak hek_x_ak
    let x0 : PreKeyRepKg := ⟨ek_x, x'.ct, x'.msg⟩
    let keys0 := bobHandshakeKeysKg pqskTerm opkTerm? x0
    have hctr'_le : msg'.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps := by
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
    {c' : RecvChain} {st' salt' seed' : DY.Bytes}
    (hopk : bobOpkKg? ks p = some opkTerm?)
    (hpq : bobPqskKg? ks p = some pqskTerm)
    (hguard : bobTrialGuardKg ks tr p x msg₀ opkTerm? = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hNotKnows : ¬ seed'.AttackerKnows tr)
    (hMacBytes : gamma interp S g
      (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire) =
      gamma interp S g msg₀.mac)
    (hNotOwn : ¬ DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg
      interp S g (fun u => u.AttackerKnows tr) salts msg₀ (bobTrialsKeygen ks tr p x msg₀)) :
    ∃ salt₁ ∈ salts,
      gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
        gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
      gamma interp S g (trMsgKeys salt₁ seed').macKey =
        gamma interp S g (trMsgKeys salt' seed').macKey ∧
      gamma interp S g (trMsgKeys salt₁ seed').iv =
        gamma interp S g (trMsgKeys salt' seed').iv := by
  have hbt := bobTrialsKeygen_some_some hopk hpq hguard hcmk
  have hmem_ctx :
      ({ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))
         myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))
         extra := [(bobHandshakeKeysKg pqskTerm opkTerm? x).rk,
                   (bobHandshakeKeysKg pqskTerm opkTerm? x).ck,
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
    (hopk : bobOpkKg? ks p = some opkTerm?)
    (hpq : bobPqskKg? ks p = some pqskTerm)
    (hguard : bobTrialGuardKg ks (runTraceN ks ss) p x msg₀ opkTerm? = true)
    (hparse₀ : DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg₀)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg₀)
      msg₀.counter = some (seed₁, c'))
    (hsalt₁ : salt₁ ∈ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss)
    (hmac_ne_nil : gamma interp S g msg₀.mac ≠ [])
    (hns : Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded msg₀.mac)
    (hpt : msg₀.mac ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis)
    (hpt_vis : ∀ v ∈ vis, v.kind = .pt → ∃ idx, v.terms = [randTerm idx 32])
    (hNotMemo : ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows (runTraceN ks ss)) (runTraceN ks ss) vis
      ([x.ek, x.ct, x.msg] ++
        (bobTrialsKeygen ks (runTraceN ks ss) p x msg₀).flatMap
          (trialTermsKg (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss) msg₀))
      [])
    (hMacEq : gamma interp S g msg₀.mac =
      gamma interp S g
        (computeMac (trMsgKeys salt₁ seed₁).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)) :
    (gamma' interp S g msg₀.mac).shape =
      (gamma' interp S g
        (computeMac (trMsgKeys salt₁ seed₁).macKey
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
          (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire)).shape := by
  let cmac := computeMac (trMsgKeys salt₁ seed₁).macKey
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire
  have hno := Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀
  have hself_mac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g msg₀.mac
    hmac_ne_nil hns hno
  have hmac_in_msg :
      (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
        (gamma' interp S g x.msg).memo := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse₀]
    exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _ hself_mac
  have hself_cmac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g cmac
    (hMacEq ▸ hmac_ne_nil) (Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded_computeMac _ _ _ _)
    (Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_computeMac _ _ _ _)
  have hcmac_mem : cmac ∈ (bobTrialsKeygen ks (runTraceN ks ss) p x msg₀).flatMap
      (trialTermsKg (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss) msg₀) :=
    computeMac_mem_bobTrialTermsKg hopk hpq hguard hcmk hsalt₁
  have hcmac_not_pt : cmac ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis :=
    trunc8_not_mem_plaintextTermsKg vis hpt_vis _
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
  ∃ (salt₁ : DY.Bytes),
    salt₁ ∈ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss ∧
    (gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
      gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').macKey =
      gamma interp S g (trMsgKeys salt' seed').macKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').iv =
      gamma interp S g (trMsgKeys salt' seed').iv) ∧
    ∃ (pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : DY.Bytes)
      (ns_s pn_s : UInt32) (t_s : Nat) (st_s : DY.Libsignal.TripleRatchet.TRState),
      let wire_s := DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a_s)
        ns_s pn_s
        (DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey
          (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
      let inp₀ := DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt_s seed_s).macKey
        (DY.Concat.concat myIk_s (DY.Concat.concat peerIk_s wire_s))
      msg₀.mac = DY.Trunc.trunc8 inp₀ ∧
      (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss) ∧
      pqSalt_s.AttackerKnows (runTraceN ks ss) ∧
      (DY.Concat.concat wire_s (DY.Trunc.trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a_s = randTerm t_s 32 ∧
      st_s ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk_s ∧
      st_s.peerIk = peerIk_s ∧
      (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed_s ∧
      (gamma' interp S g inp₀).shape =
        (gamma' interp S g
          (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed').macKey
            (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
              (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)))
                msg₀.wire)))).shape

private def BsG1cOwnKeyCaseKg
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (msg₀ : TRSignalMsg) (seed' salt' : DY.Bytes) : Prop :=
  ∃ (salt₁ inp₀ : DY.Bytes),
    salt₁ ∈ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss ∧
    (gamma interp S g (trMsgKeys salt₁ seed').cipherKey =
      gamma interp S g (trMsgKeys salt' seed').cipherKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').macKey =
      gamma interp S g (trMsgKeys salt' seed').macKey ∧
     gamma interp S g (trMsgKeys salt₁ seed').iv =
      gamma interp S g (trMsgKeys salt' seed').iv) ∧
    msg₀.mac = DY.Trunc.trunc8 inp₀ ∧
    inp₀.AttackerKnows (runTraceN ks ss) ∧
    (gamma' interp S g inp₀).shape =
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed').macKey
          (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
            (DY.Concat.concat (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)))
              msg₀.wire)))).shape

private theorem bsKg_g1a_case_split
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (p : PreKeyFields) (x' : PreKeyRepKg) (msg₀ : TRSignalMsg)
    (pqskTerm : DY.Bytes) (opkTerm? : Option DY.Bytes)
    (st' salt' seed' : DY.Bytes) (c' : RecvChain)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hx'_msg_ak : x'.msg.AttackerKnows (runTraceN ks ss))
    (hopk : bobOpkKg? ks p = some opkTerm?)
    (hpq : bobPqskKg? ks p = some pqskTerm)
    (hguard : bobTrialGuardKg ks (runTraceN ks ss) p x' msg₀ opkTerm? = true)
    (hparse₀ : DY.Libsignal.TripleRatchet.parseTrSignalMsg x'.msg = some msg₀)
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg₀)
      msg₀.counter = some (seed', c'))
    (hspqr' : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hmac_ne_nil : gamma interp S g msg₀.mac ≠ [])
    (hns_mac : Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded msg₀.mac)
    (hpt_mac : msg₀.mac ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis)
    (hpt_vis : ∀ v ∈ vis, v.kind = .pt → ∃ idx, v.terms = [randTerm idx 32])
    (hNotMemo : ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows (runTraceN ks ss)) (runTraceN ks ss) vis
      ([x'.ek, x'.ct, x'.msg] ++
        (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀).flatMap
          (trialTermsKg (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss) msg₀))
      [])
    (hNotOwn : ¬ DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp S g
      (fun u => u.AttackerKnows (runTraceN ks ss))
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss) msg₀
      (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀))
    (hMacBytes : gamma interp S g
      (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg₀.wire) =
      gamma interp S g msg₀.mac) :
    seed'.AttackerKnows (runTraceN ks ss) ∨
    BsG1bHonestSendCaseKg interp ks S g ss msg₀ seed' salt' ∨
    BsG1cOwnKeyCaseKg interp ks S g ss msg₀ seed' salt' := by
  by_cases hSeedKnows : seed'.AttackerKnows (runTraceN ks ss)
  · exact Or.inl hSeedKnows
  · obtain ⟨salt₁, hsalt₁, hck₁_eq, hmk₁_eq, hiv₁_eq⟩ :=
      exists_honestSalt_of_not_macTagForgery_kg hopk hpq hguard hcmk' hspqr' hSeedKnows hMacBytes
        hNotOwn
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
    have hmac₀_knows :=
      Symbolic.Swarm.CREF.TR.G1.attackerKnows_mac_of_parseTrSignalMsg hx'_msg_ak hparse₀
    have hmac_knows : (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss) := hmac_eq ▸ hmac₀_knows
    rcases macKdfSafe_kg_trunc8_inv_strong ks ss inp₀ hreach hmac_knows with
      hinp_knows | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, t_s, st_s,
        hinp_eq, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s⟩
    · exact Or.inr (Or.inr ⟨salt₁, inp₀, hsalt₁, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩,
        hmac_eq, hinp_knows, hshape_eq⟩)
    · subst hinp_eq
      exact Or.inr (Or.inl ⟨salt₁, hsalt₁, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩,
        pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s, ns_s, pn_s, t_s, st_s,
        hmac_eq, hmac_knows, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s,
        hshape_eq⟩)

/-! ### 5B.3 Subcase B1: Honest-Send MAC Branch (`rpkKg_bsG1bHonestSendCase`) -/

private theorem rpkKg_g1b_ek_honest
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes} {x' : PreKeyRepKg}
    {msg' : TRSignalMsg} {seed' : DY.Bytes} {c' : RecvChain}
    {st_s : DY.Libsignal.TripleRatchet.TRState}
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hst_s : st_s ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks
      (runTraceN ks ss))
    (hseed : (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed') :
    ∃ t, DY.X25519.normalizeX25519Key x'.ek = DY.DiffieHellman.dhPk (randTerm t 32) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  obtain ⟨hseed_eq, _⟩ := Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcmk
  have hck_eq : st_s.cks = DY.Libsignal.TripleRatchet.chainKeyAt
      (bobInitChainKg keys' msg').chainKey
      (msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat) :=
    (Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective (hseed.trans hseed_eq)).1
  have hsp : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true st_s.cks :=
    (spStateRk_runTraceN hnc hst_s).cks
  rw [hck_eq] at hsp
  have hsp1 := Symbolic.Swarm.CREF.G1bAux.spineRk_of_chainKeyAt interp S g _ hsp
  have hsp2 : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true
      (DY.Libsignal.TripleRatchet.kdfRk keys'.rk
        (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32))).2 :=
    hsp1
  obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g hsp2
  have hlog : Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_pqxdhKdf_rk_inv interp S g hrk
  obtain ⟨a, b, e, d, ss_k, hm, hroles, _⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.loggedIkmRk_roleHoles hlog
  have hb : agree x'.ek (randTerm 5 32) = b := by
    unfold pqxdhIkm at hm
    exact (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective hm).2).2).1
  obtain ⟨_, ⟨pk', t, hbdh, hek⟩, _, _⟩ := hroles
  have hikAt := ikAt_bob_runTraceN hwf hnc
  have hdh : DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x'.ek) (randTerm 5 32) =
      DY.DiffieHellman.dh pk' (randTerm t 32) := by
    rw [← hbdh, ← hb]; rfl
  have hne_t : 5 ≠ t := fun h =>
    Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_ikAt_false _ t hek (h ▸ hikAt)
  exact ⟨t, Symbolic.Swarm.CREF.G1bAux.dh_eq_dh_of_ne hne_t hdh⟩

private theorem rpkKg_bsG1bHonestSendCase
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : DY.Bytes}
    (hx' : x' ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g (runTraceN ks ss) b)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr
        DY.Libsignal.TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hdec_wire : interp DY.Libsignal.Refinement.aesCbcDecryptSymbol
      [gamma interp S g msg'.ciphertext,
       gamma interp S g (trMsgKeys salt' seed').cipherKey,
       (gamma interp S g (trMsgKeys salt' seed').iv).take 16] = some pt)
    (hCase : BsG1bHonestSendCaseKg interp ks S g ss msg' seed' salt') :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain)
      (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks S g (runTraceN ks ss) b ∧
      DY.Libsignal.PQXDH.isCanonicalKey x.ek = true ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        DY.Libsignal.TripleRatchet.spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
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
  have hek_canon : DY.X25519.leValue ((gamma interp S g x'.ek).map BitVec.toNat) <
      DY.X25519.p25519 := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.1
  have hek_tf : DY.Libsignal.PQXDH.Refinement.X25519TorsionFree (gamma interp S g x'.ek) := by
    rw [hek_g, hek_eq_drop]; exact hc.baseKey_ok.2.2.2
  have hseed_eq : seed_s = seed' := by
    have hu := spineRk_bobSeedKg (T := runTraceN ks ss) hcmk
    have hv : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
        (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true seed_s := by
      rw [← hseed_s]
      exact Symbolic.Swarm.CREF.CliPure.spineRk_mono (fun _ _ h => Or.inl h)
        (.ckStep2 (spStateRk_runTraceN hnc hst_s).cks)
    exact oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak halice_len32
      hv hu hseed_sh rfl
  have hIk := availableIkShapeId_runTraceN hnc hst_s
  have hmyIk_eq : myIk_s = serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) := by
    rw [← hmyIk_s] at hmyIk_sh ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_of_shape_eq_of_shapeId hIk.1
      (Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk
        (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk
          (Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 0))) hmyIk_sh
  have hpeerIk_eq : peerIk_s = serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) := by
    rw [← hpeerIk_s] at hpeerIk_sh ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_of_shape_eq_of_shapeId hIk.2
      (Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk
        (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk
          (Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 5))) hpeerIk_sh
  obtain ⟨t_e, hek_key⟩ := rpkKg_g1b_ek_honest interp S g hwf hnc hcmk hst_s (hseed_s.trans hseed_eq)
  have hek_gamma : gamma interp S g (DY.X25519.normalizeX25519Key x'.ek) =
      gamma interp S g x'.ek :=
    Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
      hcontracts.2.2 x'.ek (randTerm t_e 32) hek_key hek_canon hek_tf
  let ct_s := DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey
    (trMsgKeys pqSalt_s seed_s).iv m_s
  let wire_s := DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a_s)
    ns_s pn_s ct_s pqMsg_s
  let t' := DY.Concat.concat wire_s msg'.mac
  let msg₁ : TRSignalMsg :=
    { wire := wire_s, mac := msg'.mac, version := messageVersion,
      ratchetKey := DY.DiffieHellman.dhPk a_s, counter := ns_s,
      ciphertext := ct_s, pqRatchet := pqMsg_s }
  have hmac' : msg'.mac = computeMac (trMsgKeys pqSalt_s seed_s).macKey myIk_s peerIk_s wire_s := by
    unfold computeMac; exact hmac_eq
  obtain ⟨hver_eq, hsh_rk, hctr_eq, hsh_ct, hsh_pq⟩ :
      messageVersion = msg'.version ∧
      (gamma' interp S g (DY.DiffieHellman.dhPk a_s)).shape =
        (gamma' interp S g msg'.ratchetKey).shape ∧
      ns_s = msg'.counter ∧
      (gamma' interp S g ct_s).shape = (gamma' interp S g msg'.ciphertext).shape ∧
      (gamma' interp S g pqMsg_s).shape = (gamma' interp S g msg'.pqRatchet).shape := by
    unfold DY.Libsignal.TripleRatchet.parseTrSignalMsg at hparse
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
  have hct_gamma := Symbolic.Swarm.CREF.TR.G1.gamma_eq_of_shape_eq interp S g ct_s msg'.ciphertext
    hsh_ct
  have hpq_gamma := Symbolic.Swarm.CREF.TR.G1.gamma_eq_of_shape_eq interp S g pqMsg_s msg'.pqRatchet
    hsh_pq
  have hwire_gamma := Symbolic.Swarm.CREF.TR.G1.gamma_eq_of_shape_eq interp S g wire_s msg'.wire
    hwire_sh
  have hparse₁ : DY.Libsignal.TripleRatchet.parseTrSignalMsg t' = some msg₁ := by
    dsimp only [t', msg₁]; rw [hmac']
    exact Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac
      (DY.DiffieHellman.dhPk a_s) ns_s pn_s ct_s pqMsg_s
      (trMsgKeys pqSalt_s seed_s).macKey myIk_s peerIk_s
  have ht'_gamma : gamma interp S g t' = gamma interp S g x'.msg := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse]
    dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.gamma_concat, Symbolic.Swarm.CREF.TR.gamma_concat,
      hwire_gamma]
  have hv_var : (DY.DiffieHellman.dhPk (randTerm t_e 32)).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none _ _
  have hv_lit : (DY.DiffieHellman.dhPk (randTerm t_e 32)).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none _ _
  have hkk : DY.X25519.normalizeX25519Key (DY.X25519.normalizeX25519Key x'.ek) =
      DY.X25519.normalizeX25519Key x'.ek := by
    rw [hek_key]; simp only [DY.X25519.normalizeX25519Key, hv_var]
  have hkeys₁ : bobHandshakeKeysKg pqskTerm opkTerm?
      ⟨DY.X25519.normalizeX25519Key x'.ek, x'.ct, t'⟩ = keys' := by
    unfold keys' bobHandshakeKeysKg agree; simp only [hkk]
  have hchain : bobInitChainKg keys' msg₁ = bobInitChainKg keys' msg' := by
    unfold bobInitChainKg; dsimp only [msg₁]; rw [hrk_eq]
  have hcmk₁ : consumeMessageKey (bobInitChainKg keys' msg₁) msg₁.counter = some (seed', c') := by
    rw [hchain]; dsimp only [msg₁]; rw [hctr_eq]; exact hcmk
  have hpq_ne_s : DY.Spqr.spqrEmptyMsg msg₁.pqRatchet = false :=
    Symbolic.Swarm.CREF.TR.spqrEmptyMsg_false_of_gamma_ne_nil interp S g _
      (by dsimp only [msg₁]; rw [hpq_gamma, hpq_g]; exact hc.pqRatchet_ne)
  obtain ⟨st₁, hspqr₁⟩ : ∃ st₁, DY.Spqr.spqrRecv
      (DY.Spqr.spqrInit keys'.pqr DY.Libsignal.TripleRatchet.spqrB2A)
      msg₁.pqRatchet (preKeySpqrIndex q) = some (st₁, salt') := by
    have hspqr' : DY.Spqr.spqrRecv
        (DY.Spqr.spqrInit keys'.pqr DY.Libsignal.TripleRatchet.spqrB2A)
        msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt') := hspqr
    unfold DY.Spqr.spqrRecv at hspqr' ⊢
    rw [hpq_ne_s]
    split at hspqr'
    · cases hspqr'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hvw : (DY.Spqr.spqrInit keys'.pqr DY.Libsignal.TripleRatchet.spqrB2A).view?
          DY.Spqr.InitState.SubF =
          some ⟨keys'.pqr, DY.Libsignal.TripleRatchet.spqrB2A⟩ := by
        unfold DY.Spqr.spqrInit; exact DY.BytesView.view_pack _
      rw [hvw] at hspqr' ⊢
      dsimp only at hspqr' ⊢
      cases hd : DY.Spqr.spqrParamsDir? DY.Libsignal.TripleRatchet.spqrB2A with
      | none => rw [hd] at hspqr'; cases hspqr'
      | some dir =>
        rw [hd] at hspqr'
        simp only [Option.some.injEq, Prod.mk.injEq] at hspqr'
        exact ⟨_, by rw [← hspqr'.2]⟩
  refine ⟨⟨DY.X25519.normalizeX25519Key x'.ek, x'.ct, t'⟩, msg₁, c', st₁, salt', seed',
    pqSalt_s, m_s, rfl,
    ⟨Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek_ak, hct_ak, ?_, ?_, p₀, hp₀, ?_⟩,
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
  · show DY.Libsignal.PQXDH.isCanonicalKey (DY.X25519.normalizeX25519Key x'.ek) = true
    rw [hek_key]
    simp only [DY.Libsignal.PQXDH.isCanonicalKey, DY.Libsignal.PQXDH.x25519LowOrder,
      DY.X25519.normalizeX25519Key, hv_var, DY.Literal.bytesToLiteral,
      DY.Literal.CanMkLiteral.bytesToLiteral, hv_lit]; rfl
  · dsimp only [msg₁]; rw [hrk_eq]; exact hlow'
  · dsimp only [msg₁]; rw [hmac', ← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]
  · dsimp only [msg₁, ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _
  · have hpqs_gamma := Symbolic.Swarm.CREF.TR.G1.gamma_eq_of_shape_eq interp S g pqSalt_s salt₁ hpq_sh
    have hseed_gamma : gamma interp S g seed_s = gamma interp S g seed' := by rw [hseed_eq]
    rw [← hck_eq, ← hiv_eq] at hdec_wire
    exact Symbolic.Swarm.CREF.TR.G1.gamma_m_eq_ptext_of_decOk interp hcontracts.1 S g
      hpqs_gamma hseed_gamma hct_gamma hdec_wire

/-! ### 5B.4 Subcase B2: Own-Key MAC Branch Exclusion (`rpkKg_not_bsG1cOwnKeyCase`) -/

private def BobQKg (keys' : HandshakeKeys) (msg' : TRSignalMsg) (v : DY.Bytes) : Prop :=
  (∃ (j : Nat) (b : Bool),
    v = Symbolic.Swarm.CREF.CliPure.ckOut b
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)) ∨
  v = keys'.rk

private def SeedSepAKBobKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (T : ExecTrace) (Q : DY.Bytes → Prop) : Prop :=
  ∀ (u' v' : DY.Bytes), u'.AttackerKnows T →
    (Symbolic.Swarm.CREF.TR.G1.HonestKdfOut T u' ∨ Symbolic.Swarm.CREF.TR.G1.Spine.SkippedSeedLogged T u') →
    Q v' → (gamma' interp S g u').shape = (gamma' interp S g v').shape →
    u' = v' ∨ v'.AttackerKnows T ∨
      ∃ (s i₀ : DY.Bytes), u' = DY.KdfExtract.kdfExtract s i₀ ∧
        s.AttackerKnows T ∧ i₀.AttackerKnows T

private theorem seedSepAK_bobQKg_of_recvChainSpine
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {c : RecvChain} (hc : Symbolic.Swarm.CREF.TR.G1.RecvChainSpine (runTraceN ks ss) c)
    (b_u : Bool) {v' : DY.Bytes}
    (hv : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' v')
    (hsh : (gamma' interp S g (Symbolic.Swarm.CREF.CliPure.ckOut b_u c.chainKey)).shape =
      (gamma' interp S g v').shape) :
    Symbolic.Swarm.CREF.CliPure.ckOut b_u c.chainKey = v' ∨
      v'.AttackerKnows (runTraceN ks ss) ∨
      ∃ (s i₀ : DY.Bytes),
        Symbolic.Swarm.CREF.CliPure.ckOut b_u c.chainKey = DY.KdfExtract.kdfExtract s i₀ ∧
        s.AttackerKnows (runTraceN ks ss) ∧ i₀.AttackerKnows (runTraceN ks ss) := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  rcases hc with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ |
      ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j_u, hcj, _⟩
  · have hroot_sp : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
        (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true
        (Symbolic.Swarm.CREF.CliPure.ckOut b_u c.chainKey) := by
      rw [hcj]
      obtain ⟨p', st', i', j', hst', hcks, _⟩ := hH
      have hsp0 : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
          (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) true
          (createChain rk' c.ratchetKey (randTerm t 32)).2 :=
        Symbolic.Swarm.CREF.G1bAux.spineRk_of_chainKeyAt interp S g j'
          (hcks ▸ (Symbolic.Swarm.CREF.TR.G1.Spine.spStateRk_of_trStoredAt
            (traceOkR_runTraceN hnc) hst').cks)
      exact Symbolic.Swarm.CREF.CliPure.spineRk_ckOut b_u
        (Symbolic.Swarm.CREF.CliPure.spineRk_chainKeyAt
          (Symbolic.Swarm.CREF.CliPure.spineRk_mono (fun _ _ h => Or.inl h) hsp0) j_u)
    rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · have hv_sp := spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
        (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') j_v b_v
      exact .inl (oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak
        halice_len32 hroot_sp hv_sp hsh rfl)
    · rw [hcj, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at hsh
      have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [hrk_eq] at hsh
      exact absurd hsh (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq]
    exact .inr (.inr (Symbolic.Swarm.CREF.CliPure.ckOut_hkdfBlock2_split_of_ak hprk b_u j_u))
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hcj, Symbolic.Swarm.CREF.CliPure.pqxdhKdf_ck_eq,
        Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at hsh
      have hroot := (Symbolic.Swarm.CREF.CliPure.ckOut_align hsh).2.2
      have hlbl := (Symbolic.Swarm.CREF.CliPure.hkdfBlock2_inj hroot).2
      exact absurd hlbl.symm (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_pq interp S g)
    · rw [hcj, Symbolic.Swarm.CREF.CliPure.pqxdhKdf_ck_eq] at hsh
      have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [hrk_eq] at hsh
      exact absurd hsh (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

private theorem seedSepAK_bobQKg
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (pqskTerm : DY.Bytes) {opkTerm? : Option DY.Bytes}
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32) :
    SeedSepAKBobKg interp S g (runTraceN ks ss)
      (BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg') := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  intro u' v' _ hu hv hsh
  rcases hu with ⟨me, st, idx, hst, rfl | rfl | ⟨c, hc, rfl⟩⟩ | ⟨k, ses, pk, n, rIdx, src, hev⟩
  · obtain ⟨prk, hrk⟩ := Symbolic.Swarm.CREF.CliPure.stored_rk_form hreach hst
    rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hrk, Symbolic.Swarm.CREF.CliPure.createChain_snd_eq] at hsh
      exact absurd hsh.symm (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
    · have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [hrk, hrk_eq] at hsh
      exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock1_inj hsh).2
        (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_pq interp S g)
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · have hu_sp : Symbolic.Swarm.CREF.TR.G1.Spine.SpineRk
          (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true st.cks :=
        Symbolic.Swarm.CREF.CliPure.spineRk_mono (fun _ _ h => Or.inl h)
          (Symbolic.Swarm.CREF.TR.G1.Spine.spStateRk_of_trStoredAt
            (traceOkR_runTraceN hnc) hst).cks
      have hv_sp := spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
        (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') j_v b_v
      exact .inl (oppParity_of_spineRk_bobKg interp hwf S g hnc hopk_valid hreach hct_ak
        halice_len32 hu_sp hv_sp hsh rfl)
    · obtain ⟨rk1, k, j_u, hcks, _⟩ :=
        Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst
      have hsh' : (gamma' interp S g
          (Symbolic.Swarm.CREF.CliPure.ckOut false
            (DY.Libsignal.TripleRatchet.chainKeyAt (createChain rk1 k st.dhs).2 j_u))).shape =
          (gamma' interp S g keys'.rk).shape := by
        simpa [Symbolic.Swarm.CREF.CliPure.ckOut, ← hcks] using hsh
      have hrk_eq : keys'.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
              (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)))
          DY.Libsignal.PQXDH.pqxdhLabel := rfl
      rw [Symbolic.Swarm.CREF.CliPure.createChain_snd_eq, hrk_eq] at hsh'
      exact absurd hsh' (Symbolic.Swarm.CREF.CliPure.ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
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
    (h7 : ∀ b1, (gamma' interp S g (DY.Concat.concat b1
        (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel
          (DY.Libsignal.TripleRatchet.litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape)
    (hu : u.AttackerKnows T)
    (hsh : (gamma' interp S g u).shape =
      (gamma' interp S g (DY.KdfExtract.kdfExtract s₁ i₁)).shape) :
    (DY.KdfExtract.kdfExtract s₁ i₁).AttackerKnows T ∨
      ∃ s' i', u = DY.KdfExtract.kdfExtract s' i' ∧
        (gamma' interp S g s').shape = (gamma' interp S g s₁).shape ∧
        (gamma' interp S g i').shape = (gamma' interp S g i₁).shape ∧
        s'.AttackerKnows T ∧ i'.AttackerKnows T := by
  obtain ⟨s', i', hu_eq, hs, hi, hprov⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_outer interp S g hT hu hsh
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases hSP u _ hu hH hQv hsh with h | h | ⟨s'', i'', hu'', hs'', hi''⟩
    · exact .inl (h ▸ hu)
    · exact .inl h
    · obtain ⟨h1, h2⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective (hu_eq.symm.trans hu'')
      exact .inr ⟨s', i', hu_eq, hs, hi, h1 ▸ hs'', h2 ▸ hi''⟩
  · exact absurd hi (h7 b1)
  · exact .inr ⟨s', i', hu_eq, hs, hi, hs', hi'⟩

private theorem peel_bobChain_chainKeyAtKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    {keys' : HandshakeKeys} {msg' : TRSignalMsg}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (hSP : SeedSepAKBobKg interp S g T (BobQKg keys' msg')) :
    ∀ (j : Nat) {u : DY.Bytes}, u.AttackerKnows T →
      (gamma' interp S g u).shape =
        (gamma' interp S g (DY.Libsignal.TripleRatchet.chainKeyAt
          (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)).shape →
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j).AttackerKnows T ∨
      ∃ u₀ : DY.Bytes, u₀.AttackerKnows T ∧
        (gamma' interp S g u₀).shape =
          (gamma' interp S g (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2).shape
  | 0, u, hu, hsh => .inr ⟨u, hu, hsh⟩
  | j + 1, u, hu, hsh => by
    rw [Symbolic.Swarm.CREF.TR.G1.chainKeyAt_succ_eq_kdfCk_fst] at hsh ⊢
    have hQv : BobQKg keys' msg'
        (DY.KdfExtract.kdfExtract
          (DY.Libsignal.TripleRatchet.chainKeyAt
            (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)
          (DY.Libsignal.TripleRatchet.litByte 2)) :=
      .inl ⟨j + 1, false, (Symbolic.Swarm.CREF.TR.G1.chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩
    rcases peel_stepAK_bobKg hreach hSP hQv
        (Symbolic.Swarm.CREF.TR.G1.Spine.no7_lit interp S g _) hu hsh with
      h | ⟨s', _, _, hs, -, hs', -⟩
    · exact .inl h
    · rcases peel_bobChain_chainKeyAtKg hreach hSP j hs' hs with h | h
      · exact .inl (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac h
          (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _))
      · exact .inr h

private theorem ikmHolesKemK_bobPreKeyIkmKg
    (interp : ExternInterpretation) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ss : List Step}
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hpq : bobPqskTerm? ks kid = some pqskTerm)
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hek_ak : x'.ek.AttackerKnows (runTraceN ks ss))
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp S g (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.IkmHolesKemK interp S g (runTraceN ks ss)
      (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) := by
  obtain ⟨⟨t_pq, hpq_eq⟩, hpqpk_ak⟩ := pqpk_attackerKnows_of_bobPqskTerm? hwf ss hpq
  refine ⟨agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32),
    agree x'.ek (randTerm 5 32), agree x'.ek (randTerm 10 32),
    opkTerm?.map (agree x'.ek ·), bobKemShareKg pqskTerm x'.ct, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (randTerm 0 32)), 10, rfl,
      Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key
        (Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network (runTraceN_at?_2 hwf ss))⟩
  · exact ⟨DY.X25519.normalizeX25519Key x'.ek, 5, rfl,
      Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek_ak⟩
  · exact ⟨DY.X25519.normalizeX25519Key x'.ek, 10, rfl,
      Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek_ak⟩
  · intro d hd
    rcases hopk_valid with rfl | ⟨oidx, _, rfl⟩
    · cases hd
    · simp only [Option.map_some, Option.some.injEq] at hd; subst hd
      exact ⟨DY.X25519.normalizeX25519Key x'.ek, 22 + 10 * oidx, rfl,
        Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hek_ak⟩
  · exact Symbolic.Swarm.CREF.TR.G1.Spine.kemKnownFromTwin_bobKemShare interp S g hreach
      halice_len32 hpq_eq hct_ak hpqpk_ak

private theorem rpkKg_not_bsG1cOwnKeyCase
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (halice_len32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp S g (runTraceN ks ss))
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {opkTerm? : Option DY.Bytes}
    (hpq : bobPqskTerm? ks kid = some pqskTerm)
    (hopk_valid : opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32))
    {x' : PreKeyRepKg} {msg' : TRSignalMsg} {seed' salt' : DY.Bytes} {c' : RecvChain}
    (hek_ak : x'.ek.AttackerKnows (runTraceN ks ss))
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (hmsg_ak : x'.msg.AttackerKnows (runTraceN ks ss))
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hseed_ak : ¬ seed'.AttackerKnows (runTraceN ks ss))
    (hCase : BsG1cOwnKeyCaseKg interp ks S g ss msg' seed' salt') : False := by
  let T := runTraceN ks ss
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hrk_ak : msg'.ratchetKey.AttackerKnows T :=
    (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).1
  obtain ⟨salt₁, inp₀, _, _, hmac₀, hinp_ak, hsh⟩ := hCase
  obtain ⟨ck₁, hseed'_kdf, _⟩ :=
    Symbolic.Swarm.CREF.MacInv.consumeMessageKey_eq_some_kdfExtract _ _ _ _ hcmk
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh⟩ :=
    hmac_wire_attackerKnows_inv_memo_of_kdf_kg interp S g hreach x'.msg msg' hparse ck₁ salt₁ seed'
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) inp₀ hseed'_kdf hinp_ak hsh
  have halice_slot : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot T t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32 := by
    intro t hs
    obtain ⟨_, _, _, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, _, _, hevA⟩ := hs
    exact halice_len32 t a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ hevA
  have hSP := seedSepAK_bobQKg interp hwf S g hnc pqskTerm hopk_valid msg' hreach hct_ak halice_slot
  let j₀ := msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat
  have hseed_eq : seed' = DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
      (DY.Libsignal.TripleRatchet.litByte 1) :=
    (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcmk).1
  have hseed₀_sh' : (gamma' interp S g seed₀).shape =
      (gamma' interp S g (DY.KdfExtract.kdfExtract
        (DY.Libsignal.TripleRatchet.chainKeyAt
          (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
        (DY.Libsignal.TripleRatchet.litByte 1))).shape := hseed_eq ▸ hseed₀_sh
  have hQ_seed : BobQKg keys' msg' (DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.chainKeyAt
        (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j₀)
      (DY.Libsignal.TripleRatchet.litByte 1)) := .inl ⟨j₀, true, rfl⟩
  rcases peel_stepAK_bobKg hreach hSP hQ_seed
      (Symbolic.Swarm.CREF.TR.G1.Spine.no7_lit interp S g _) hseed₀_ak hseed₀_sh' with
      h | ⟨s₁, _, _, hs₁_sh, -, hs₁_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ h)
  rcases peel_bobChain_chainKeyAtKg hreach hSP j₀ hs₁_ak hs₁_sh with hck_ak | ⟨u₀, hu₀_ak, hu₀_sh⟩
  · exact hseed_ak (hseed_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac hck_ak
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _))
  have hQ_cc : BobQKg keys' msg' (DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.hmac keys'.rk
        (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
      (DY.Concat.concat
        (DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac keys'.rk
            (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)))
          (DY.Libsignal.TripleRatchet.lit "WhisperRatchet"))
        (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
          (DY.Libsignal.TripleRatchet.litByte 2)))) := .inl ⟨0, false, rfl⟩
  rcases peel_stepAK_bobKg hreach hSP hQ_cc
      (Symbolic.Swarm.CREF.TR.G1.Spine.no7_wr2 interp S g _) hu₀_ak hu₀_sh with
      hcc_ak | ⟨s₂, _, _, hs₂_sh, -, hs₂_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac
      (Symbolic.Swarm.CREF.TR.G1.attackerKnows_chainKeyAt_srk j₀ hcc_ak)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _))
  have hd_hole : Symbolic.Swarm.CREF.TR.G1.Spine.DhHoleK (·.AttackerKnows T)
      (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)) :=
    ⟨DY.X25519.normalizeX25519Key msg'.ratchetKey, 10, rfl,
      Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hrk_ak⟩
  obtain ⟨rk', _, _, hrk'_sh, hrk'_ak, hd_ak⟩ :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_rk interp S g hreach hd_hole hs₂_ak hs₂_sh
  let ikm := pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
    (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)
  have hrk_eq : keys'.rk = DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt ikm)
      (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (DY.Libsignal.TripleRatchet.litByte 1)) := rfl
  have hQ_rk : BobQKg keys' msg' (DY.KdfExtract.kdfExtract
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt ikm)
      (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (DY.Libsignal.TripleRatchet.litByte 1))) :=
    .inr hrk_eq.symm
  rcases peel_stepAK_bobKg hreach hSP hQ_rk
      (Symbolic.Swarm.CREF.TR.G1.Spine.no7_x1 interp S g _) hrk'_ak hrk'_sh with
      hrk_ak' | ⟨s₃, _, _, hs₃_sh, -, hs₃_ak, -⟩
  · have hcc_ak : (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
      Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock2
        (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac (hrk_eq ▸ hrk_ak') hd_ak)
        (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)
    exact hseed_ak (hseed_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac
      (Symbolic.Swarm.CREF.TR.G1.attackerKnows_chainKeyAt_srk j₀ hcc_ak)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _))
  have hikm_ak : ikm.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.peel_ikm interp S g hreach
      (ikmHolesKemK_bobPreKeyIkmKg interp hwf S g hpq hopk_valid hreach hek_ak hct_ak halice_len32)
      hs₃_ak hs₃_sh
  have hrk_ak' : keys'.rk.AttackerKnows T :=
    hrk_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock1
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _) hikm_ak)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)
  have hcc_ak : (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.ak_hkdfBlock2
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac hrk_ak' hd_ak)
      (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _)
  exact hseed_ak (hseed_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.ak_hmac
    (Symbolic.Swarm.CREF.TR.G1.attackerKnows_chainKeyAt_srk j₀ hcc_ak)
    (Symbolic.Swarm.CREF.TR.G1.Spine.ak_lit _))

/-! ### 5B.5 Assembly (`rpkKg_exactRep_of_not_bobStartCollision`) -/

private theorem rpkKg_exactRep_of_not_bobStartCollision
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    {x' : PreKeyRepKg}
    (hx' : x' ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b)
    (hnbsc : ¬ DY.Libsignal.Composed.Refinement.Keygen.BobSessionStartCollidesOrImplicitRejectsOnKeygen
      interp kyber1024KeyPair ks (realOpaqueSem interp) g' (runTraceN ks ss') vis'
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss') q x') :
    ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain)
      (spqr_out salt seed pqSalt m : DY.Bytes),
      x.ct = x'.ct ∧
      x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b ∧
      DY.Libsignal.PQXDH.isCanonicalKey x.ek = true ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg ∧
      DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
        some (seed, c_out) ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
        DY.Libsignal.TripleRatchet.spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (spqr_out, salt) ∧
      pqSalt.AttackerKnows (runTraceN ks ss') ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
        (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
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
  have hnbsc_m :
      ¬ (DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks (realOpaqueSem interp) g'
          (fun u => u.AttackerKnows (runTraceN ks ss')) (runTraceN ks ss') vis'
          ([x'.ek, x'.ct, x'.msg] ++
            (bobTrialsKeygen ks (runTraceN ks ss') q x' msg').flatMap
              (trialTermsKg (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss') msg'))
          [] ∨
        DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp (realOpaqueSem interp) g'
          (fun u => u.AttackerKnows (runTraceN ks ss'))
          (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss') msg'
          (bobTrialsKeygen ks (runTraceN ks ss') q x' msg')) := by
    intro h
    apply hnbsc
    right
    rw [hparse]
    exact h
  have hNotMemo := fun h => hnbsc_m (Or.inl h)
  have hNotOwn := fun h => hnbsc_m (Or.inr h)
  obtain ⟨hopk_q, hpq_q, hguard⟩ := bobTrialGuardKg_of_contract hcontracts hwf hstepInv hc hex' hnrc'
    hx'_mem hparse
  obtain ⟨c', stSpqr', salt', seed', hcmk', hspqr', _, _, _, hmac_T_gamma, hdec_wire⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc hnk hx'_mem hparse
  have hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false :=
    Symbolic.Swarm.CREF.CliPure.x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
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
  have hns_mac : Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded msg'.mac := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg at hspqr_f
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hspqr_f
    unfold Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded
    simp [hspqr_f]
  have hpt_mac : msg'.mac ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis' := by
    intro hmem
    unfold DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨v, hv_filt, hv_t⟩ := hmem
    rw [List.mem_filter] at hv_filt
    obtain ⟨idx, hterms⟩ := hpt_vis v hv_filt.1 (by simpa using hv_filt.2)
    rw [hterms, List.mem_singleton] at hv_t
    have hle8 :=
      (Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_some_concat_and_mac_length_le_8_tr32 hparse).2
    rw [hv_t, Symbolic.Swarm.CREF.TR.G1.length_randTerm32_tr32] at hle8
    omega
  have halice_len32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp
      (realOpaqueSem interp) g' (runTraceN ks ss') :=
    aliceKemLen32_of_explainsKeygen hex'
  have halice_slot : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceN ks ss') t →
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
  · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hsetup hc hnk hx'_mem hparse hcmk'
      hspqr' hlow' hseed_ak
  · exact rpkKg_bsG1bHonestSendCase hcontracts hwf hreach hnc halice_slot hc hx'_mem hparse hcmk'
      hspqr' hlow' hdec_wire hG1b
  · by_cases hseed_ak : seed'.AttackerKnows (runTraceN ks ss')
    · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hsetup hc hnk hx'_mem hparse hcmk'
        hspqr' hlow' hseed_ak
    · exact False.elim (rpkKg_not_bsG1cOwnKeyCase hwf hreach hnc halice_len32 hc.pqsk_eq hopk_valid
        hek'_ak hct'_ak hmsg'_ak hparse hcmk' hseed_ak hG1c)

/-! ## 6. Step Execution, `CBadSigmaFrame` Transfer, and `rpkKg_bobStart_step_explains` -/

/-! ### 6.1 Step Execution, `stepView`, `StepsWF`, `StepsStateFaithfulN`, and Non-Event Appends -/

private theorem step_le_next_kg (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property

private theorem step_next_reachable_kg {s : Step} {tr : ExecTrace}
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability) (hpre : s.PreCond tr) :
    (s.next tr).Reachable DY.Libsignal.Composed.reachability :=
  DY.Trace.Reachable.Step s.toInput hpre hReach

private theorem step_network_next_kg (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  let inst : DY.ReachabilityConfig.HasStep DY.Network.reachability
      DY.Libsignal.Composed.reachability := inferInstance
  have hstep : DY.Libsignal.Composed.reachability.step (Step.network msg).toInput =
      DY.Network.reachability.step msg := inst.pf_step msg
  unfold Step.next
  rw [hstep]
  simp only [DY.Network.reachability, DY.Network.sendMessage_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]

private theorem step_network_preCond_kg {msg : DY.Bytes} {tr : ExecTrace}
    (h : msg.AttackerKnows tr) : (Step.network msg).PreCond tr := by
  let inst : DY.ReachabilityConfig.HasStep DY.Network.reachability
      DY.Libsignal.Composed.reachability := inferInstance
  exact (inst.pf_pre msg tr).mp h

private theorem step_bobStart_preCond_kg (b a : Participant) (kh : BobKeyHandles)
    (regIdxA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).PreCond tr := by
  let inst : DY.ReachabilityConfig.HasStep DY.Libsignal.Composed.bobStart.reachability
      DY.Libsignal.Composed.reachability := inferInstance
  exact (inst.pf_pre (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr).mp trivial

private theorem step_bobStart_run_kg {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ret : Nat} {tr tr' : ExecTrace}
    (h : Symbolic.Swarm.CREF.BobRuns
      (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr ret tr') :
    (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true ∧
      (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr = tr' := by
  let inst : DY.ReachabilityConfig.HasStep DY.Libsignal.Composed.bobStart.reachability
      DY.Libsignal.Composed.reachability := inferInstance
  have hstep : DY.Libsignal.Composed.reachability.step
      (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).toInput =
      DY.Libsignal.Composed.bobStart.reachability.step
        (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) :=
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
    {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {tr : ExecTrace} {wrapped : Bool}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain}
    {spqr' key seed pqSalt m : DY.Bytes}
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true)
    (hnext_s : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.bobStartTr tr b a o msg c' spqr' key seed pqSalt m)
    (hnext_m :
      (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).next tr =
      Symbolic.Swarm.CREF.bobStartTr tr b a o msg c' spqr' key seed pqSalt m) :
    DY.Libsignal.Composed.Refinement.stepView
        (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr wrapped =
      (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).vis tr := by
  unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.Move.vis
  dsimp only
  simp only [hok, ↓reduceIte, hnext_s, hnext_m]
  have hlen : (DY.Libsignal.Composed.Refinement.bobVis tr
      (Symbolic.Swarm.CREF.bobStartTr tr b a o msg c' spqr' key seed pqSalt m) mh
      (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)).length = 3 := by
    unfold DY.Libsignal.Composed.Refinement.bobVis DY.Libsignal.Composed.Refinement.rngEntry
    rw [Symbolic.Swarm.CREF.CliPure.newRandoms_bobStartTr,
      Symbolic.Swarm.CREF.CliPure.receivedPlaintext_bobStartTr]
    rfl
  rw [List.take_of_length_le (Nat.le_of_eq hlen)]

private theorem stepsWF_append_iff_kg :
    ∀ (xs ys : List Step) (tr : ExecTrace),
      DY.Libsignal.Composed.Refinement.StepsWF (xs ++ ys) tr ↔
        DY.Libsignal.Composed.Refinement.StepsWF xs tr ∧
        DY.Libsignal.Composed.Refinement.StepsWF ys (runSteps xs tr)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | s :: xs, ys, tr => by
    simp only [List.cons_append, DY.Libsignal.Composed.Refinement.StepsWF, runSteps,
      stepsWF_append_iff_kg xs ys (s.next tr), and_assoc]

private theorem stepsStateFaithfulN_append_noLoad_kg {ks : KeygenSetup} {ss δ : List Step}
    (h : DY.Libsignal.Composed.Refinement.Keygen.StepsStateFaithfulN ks ss)
    (hδ : ∀ s ∈ δ, s.stateLoad? = none) :
    DY.Libsignal.Composed.Refinement.Keygen.StepsStateFaithfulN ks (ss ++ δ) := by
  intro i j si sj p k b hij hsi hsj hli hok hlj
  have hi_lt : i < ss.length := by
    by_contra hge
    have hge' : ss.length ≤ i := Nat.le_of_not_lt hge
    rw [List.getElem?_append_right hge'] at hsi
    have hmem : si ∈ δ := List.mem_of_getElem? hsi
    rw [hδ si hmem] at hli
    cases hli
  have hj_lt : j < ss.length := by
    by_contra hge
    have hge' : ss.length ≤ j := Nat.le_of_not_lt hge
    rw [List.getElem?_append_right hge'] at hsj
    have hmem : sj ∈ δ := List.mem_of_getElem? hsj
    rw [hδ sj hmem] at hlj
    cases hlj
  rw [List.getElem?_append_left hi_lt] at hsi
  rw [List.getElem?_append_left hj_lt] at hsj
  rw [List.take_append_of_le_length (Nat.le_of_lt hi_lt)] at hok
  exact h i j si sj p k b hij hsi hsj hli hok hlj

private theorem getKey_eq_some_of_at?_kg {tr : ExecTrace} {b : Participant} {idx : Nat}
    {k : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes}
    (hat : tr.at? idx = some (StE b { kind := k, sk := sk })) :
    ((DY.Libsignal.PQXDH.getKey b idx k).run tr).1 = some sk := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst,
    Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst,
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

private theorem getEventAt_pq_append_net_lt {tr : ExecTrace} {msg : DY.Bytes} {i : Nat}
    (hi : i < tr.length) :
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

private theorem cBadSigmaFrame_symm {g₁ g₂ : Ghost} {n : Nat}
    (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ n) :
    Symbolic.Swarm.CREF.CBadSigmaFrame g₂ g₁ n :=
  ⟨fun ts hts len => (hfr.1 ts hts len).symm, hfr.2.symm⟩

private theorem randTerm_inj_kg {ts₁ n₁ ts₂ n₂ : Nat} (h1 : n₁ ≠ 0) (h2 : n₂ ≠ 0)
    (heq : randTerm ts₁ n₁ = randTerm ts₂ n₂) : ts₁ = ts₂ ∧ n₁ = n₂ := by
  have _ := h1; have _ := h2
  have hview := congrArg (fun b => DY.Bytes.view? b DY.Random.Random) heq
  simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq] at hview
  injection hview with hts hn
  exact ⟨hts, hn⟩

private theorem lt_of_stampsLt_randTerm_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts k n : Nat} (hn : n ≠ 0)
    (h : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts (randTerm k n)) :
    k < ts := by
  have hmem : (randTerm k n, (gamma' interp S g (randTerm k n)).shape,
      (gamma' interp S g (randTerm k n)).bytes) ∈ (gamma' interp S g (randTerm k n)).memo := by
    unfold randTerm
    rw [gamma'_pack_random]
    simp [DY.Libsignal.Composed.Refinement.concretizeRandom, hn,
      DY.Libsignal.Composed.Refinement.node]
  exact h (randTerm k n) _ _ ⟨k, n⟩ hmem (DY.BytesView.view_pack _)

/-! ### 6.2 `VisStampsLt` and `CBadSigmaFrame` Transfer on `KeygenSetup` -/

private theorem fst_lt_of_mem_setupRandomsAtN (ks : KeygenSetup) {p : Nat × Nat}
    (hp : p ∈ setupRandomsAtN ks) : p.1 < (setupTraceN ks).length := by
  unfold setupRandomsAtN newIndices at hp
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hp
  simp only [DY.Trace.length_eq_1, List.mem_range', Nat.zero_add, Nat.sub_zero] at hi
  obtain ⟨i₁, hi₁, rfl⟩ := hi
  cases hat : ((setupTraceN ks).at? (1 * i₁) : Option DY.Random.ExecEntryT) with
  | none => rw [hat] at he; cases he
  | some e =>
    rw [hat] at he
    simp only [Option.map_some, Option.some.injEq] at he
    rw [← he]
    simpa using hi₁

private theorem ghostAndSemMatchKeygenSetup_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat}
    (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ ts)
    (hle : (setupTraceN ks).length ≤ ts)
    (hsetup : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g₁) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g₂ := by
  refine ⟨fun p hp => ?_, hsetup.2⟩
  rw [hfr.1 p.1 (Nat.lt_of_lt_of_le (fst_lt_of_mem_setupRandomsAtN ks hp) hle) p.2]
  exact hsetup.1 p hp

private theorem ghostWFKeygen_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} {vis : List VisEntry}
    (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ ts)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v)
    (hgwf : DY.Libsignal.Composed.Refinement.Keygen.GhostWFKeygen ks g₁ vis) :
    DY.Libsignal.Composed.Refinement.Keygen.GhostWFKeygen ks g₂ vis := by
  refine ⟨fun v hv hk k n hn hmem => ?_, ?_, ?_⟩
  · have hlt := lt_of_stampsLt_randTerm_kg hn ((hvis v hv).1 _ hmem)
    rw [hfr.1 k hlt n]
    exact hgwf.1 v hv hk k n hn hmem
  · intro t; rw [hfr.2]; exact hgwf.2.1 t
  · intro v hv hk
    refine ⟨fun hlay ek ct msg pm ht hp => ?_, fun hlay msg pm ht hp => ?_⟩
    · rw [hfr.2]; exact (hgwf.2.2 v hv hk).1 hlay ek ct msg pm ht hp
    · rw [hfr.2]; exact (hgwf.2.2 v hv hk).2 hlay msg pm ht hp

private theorem pendingPreKey_stampsLt_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts stateIdx : Nat} {tr T : ExecTrace}
    {ek ct : DY.Bytes}
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hle : tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    (h : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx = some (ek, ct)) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek ∧
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ct := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey at h
  simp only [DY.ExecTrace.getLocalStateAt] at h
  rcases hls : (tr.at? stateIdx : Option Symbolic.Swarm.CREF.TR.FreshSigma.StEntry) with _ | e
  · rw [hls] at h; cases h
  · rw [hls] at h; simp only [Option.map_some] at h
    have hdec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted tr
        (e.st.state.sessionInfo e.st.participant) stateIdx = false := by
      cases hx : DY.Libsignal.Composed.Refinement.sessionHasDecrypted tr
          (e.st.state.sessionInfo e.st.participant) stateIdx
      · rfl
      · rw [hx] at h; cases h
    rw [hdec] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨pqev₀, hpq_mem, hi⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨i, _, hce_get⟩ := List.mem_filterMap.mp hpq_mem
    rcases hce : tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with _ | cev
    · simp [hce] at hce_get
    · simp only [hce] at hce_get
      cases cev with
      | HandshakeSession s d =>
        by_cases hs : s = e.st.state.sessionInfo e.st.participant
        · simp only [hs, ↓reduceIte] at hce_get
          rcases hpq : tr.getEventAt PQXDHEvent d with _ | pqev
          · simp [hpq] at hce_get
          · simp only [hpq, Option.some.injEq] at hce_get
            subst pqev₀
            cases pqev with
            | AliceDone a b ikA ikB spk pqpk opk ek' ct' keys =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              rcases hi with ⟨hek_eq, hct_eq⟩
              subst ek'; subst ct'
              have hLog : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
                rw [DY.Trace.EventLoggedAt_eq_1]
                simp only [DY.Trace.getEventAt_eq_1] at hpq
                cases hat : (tr.at? d : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
                | none => rw [hat] at hpq; cases hpq
                | some e' =>
                  rw [hat] at hpq
                  simp only [Option.some.injEq] at hpq
                  rcases e' with ⟨ev'⟩; dsimp only at hpq; subst hpq; exact rfl
              obtain ⟨t, _, rfl, hSlot, _⟩ :=
                (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hReach).aliceDone
                  a b ikA ikB spk pqpk opk ek ct keys d hLog
              obtain ⟨_, _, _, a', b', ikA', ikB', spk', pqpk', opk', ek'', ct'', keys',
                hNetEk, hNetCt, hLog'⟩ := hSlot
              rw [DY.Trace.EventLoggedAt_eq_1] at hLog hLog'
              have hEq : (some ⟨.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek'' ct'' keys'⟩ :
                  Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
                  some ⟨.AliceDone a b ikA ikB spk pqpk opk ek ct keys⟩ :=
                hLog'.symm.trans hLog
              injection hEq with hEntry
              injection hEntry with hEvEq
              injection hEvEq with _ _ _ _ _ _ _ hEk hCt _
              subst hEk; subst hCt
              exact ⟨Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr
                  (DY.Bytes.AttackerKnows_le _ _ _ hle
                    (Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetEk)),
                Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr
                  (DY.Bytes.AttackerKnows_le _ _ _ hle
                    (Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetCt))⟩
            | _ => cases hi
        · simp [hs] at hce_get

private theorem bobOpkPk_stampsLt_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {b : Participant} {kh : BobKeyHandles}
    {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    {t : DY.Bytes} (ht : t ∈ (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t := by
  have ht' : DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr = some t := Option.mem_toList.mp ht
  unfold DY.Libsignal.Composed.Refinement.bobOpkPk at ht'
  rcases hop : kh.opk with _ | idx
  · simp [hop] at ht'
  · simp only [hop, Option.bind_some] at ht'
    rcases hgk : ((DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run tr).1 with _ | sk
    · simp [hgk] at ht'
    · simp only [hgk, Option.map_some, Option.some.injEq] at ht'
      subst ht'
      have hst : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt tr b
          { kind := .oneTimePrekey, sk := sk } idx := by
        unfold DY.Libsignal.PQXDH.getKey at hgk
        rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst,
          Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst,
          Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_snd] at hgk
        rcases hat : (tr.at? idx : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry)
          with _ | ⟨⟨p, k, sk'⟩⟩
        · simp [hat] at hgk
        · simp only [hat] at hgk
          by_cases hp : p = b
          · subst hp
            simp only [↓reduceIte] at hgk
            by_cases hk : k = .oneTimePrekey
            · subst hk
              simp only [_root_.guard, ↓reduceIte, DY.Traceful.run_eq_1] at hgk
              change some sk' = some sk at hgk
              injection hgk with hsk_eq; subst hsk_eq; exact hat
            · simp only [_root_.guard, hk, ↓reduceIte, DY.Traceful.run_eq_1] at hgk
              cases hgk
          · simp [hp] at hgk
      have hatT : (T.at? idx : Option Symbolic.Swarm.CREF.TR.FreshSigma.PQStEntry) =
          some ⟨⟨b, { kind := .oneTimePrekey, sk := sk }⟩⟩ := by
        have h1 := DY.Trace.at?_le (EntryT := Symbolic.Swarm.CREF.TR.FreshSigma.PQStEntry) tr T idx hle
        rwa [hst] at h1
      have hsk := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqst htr hatT
      exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_dhPk_pack interp S g ts ⟨sk⟩).mpr hsk

private theorem received_stampsLt_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    {hs : List Nat} {t : DY.Bytes} (ht : t ∈ DY.Libsignal.Composed.Refinement.received tr hs) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t := by
  unfold DY.Libsignal.Composed.Refinement.received at ht
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp ht
  exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
    (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hk)

private theorem visStampsLt_of_stepView_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace}
    {wrapped : Bool}
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hle : s.next tr ≤ T) (hlen : T.length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ DY.Libsignal.Composed.Refinement.stepView s tr wrapped) :
    Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  have hle₀ : tr ≤ T := DY.Trace.le_trans _ _ _ (step_le_next_kg s tr) hle
  have hlen' : (s.next tr).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle) hlen
  unfold DY.Libsignal.Composed.Refinement.stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => DY.Libsignal.Composed.Refinement.aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ => DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          DY.Libsignal.Composed.Refinement.encDraws
            (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr)) ++
          DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. =>
          DY.Libsignal.Composed.Refinement.encDraws
            (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hown
      · exact hown
      · exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h =>
      unfold DY.Libsignal.Composed.Refinement.aliceVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hdr
      · exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht =>
          received_stampsLt_kg hle₀ htr ht
      · refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_aliceDraws _ _ (fun t ht => ?_) hdr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
    | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
      unfold DY.Libsignal.Composed.Refinement.bobVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hrest
      · refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
        rcases List.mem_append.mp ht with hrec | hopk
        · exact received_stampsLt_kg hle₀ htr hrec
        · exact bobOpkPk_stampsLt_kg hle₀ htr hopk
      · rcases List.mem_append.mp hrest with hrng | hacc
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrng
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
          rw [List.mem_singleton.mp ht]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
        · rcases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
              (Step.next (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr) with _ | pt
          · simp [hpt] at hacc
          · simp only [hpt, Option.map_some, Option.toList_some, List.mem_singleton] at hacc
            subst hacc
            refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
            rw [List.mem_singleton.mp ht]
            exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hpt
    | messageEncrypt _ stateIdx _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
          (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hdr
      · unfold DY.Libsignal.Composed.Refinement.encSendEntry
          DY.Libsignal.Composed.Refinement.lastSent at hsend
        split at hsend
        · rename_i w hw
          split at hw
          · have hw_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
              (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hw)
            cases wrapped with
            | false =>
              rcases hppk : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩
              · simp only [hppk, List.mem_singleton] at hsend; subst hsend
                exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl
                  fun t ht => by rw [List.mem_singleton.mp ht]; exact hw_lt
              · simp [hppk] at hsend
            | true =>
              rcases hppk : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩
              · simp [hppk] at hsend
              · simp only [hppk, List.mem_singleton] at hsend; subst hsend
                obtain ⟨hek, hct⟩ := pendingPreKey_stampsLt_kg hReach hle₀ htr hppk
                refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl | rfl
                · exact hek
                · exact hct
                · exact hw_lt
          · simp at hw
        · cases hsend
    | messageEncryptAbort _ _ =>
      exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
        (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hown'
    | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
      unfold DY.Libsignal.Composed.Refinement.decVis at hown'
      rcases List.mem_append.mp hown' with h1 | hacc
      · rcases List.mem_append.mp h1 with hmsg | hrng
        · rcases hm : tr.getMessageSentAt msgIdx with _ | msgTerm
          · simp [hm] at hmsg
          · simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hmsg
            subst hmsg
            have hmt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
              (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle₀ hm)
            refine ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact hmt, ?_⟩
            cases wrapped
            · intro _ ht; cases ht
            · exact fun ek hek =>
                Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys hle₀ htr hek
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrng
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
          rw [List.mem_singleton.mp ht]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
      · rcases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
            (Step.next (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr) with _ | pt
        · simp [hpt] at hacc
        · simp only [hpt, Option.map_some, Option.toList_some, List.mem_singleton] at hacc
          subst hacc
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
          rw [List.mem_singleton.mp ht]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hpt
    | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
      unfold DY.Libsignal.Composed.Refinement.decVis at hown'
      rcases List.mem_append.mp hown' with h1 | hacc
      · rcases List.mem_append.mp h1 with hmsg | hrng
        · rcases hm : tr.getMessageSentAt msgIdx with _ | msgTerm
          · simp [hm] at hmsg
          · simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hmsg
            subst hmsg
            have hmt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
              (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle₀ hm)
            refine ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact hmt, ?_⟩
            cases wrapped
            · intro _ ht; cases ht
            · exact fun ek hek =>
                Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys hle₀ htr hek
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrng
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
          rw [List.mem_singleton.mp ht]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
      · rcases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
            (Step.next (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) tr)
            with _ | pt
        · simp [hpt] at hacc
        · simp only [hpt, Option.map_some, Option.toList_some, List.mem_singleton] at hacc
          subst hacc
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
          rw [List.mem_singleton.mp ht]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hpt
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
    | breakDH | breakKEM | invertDH _ | invertKEM _ => cases hown'
  · unfold DY.Libsignal.Composed.Refinement.exposures at hexp
    rcases List.mem_append.mp hexp with hpq | htr_exp
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hpq
      unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
      split at hj <;> (try cases hj) <;>
        (refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_;
         rcases hmsg : (s.next tr).getMessageSentAt (j + 1) with _ | m <;> simp [hmsg] at ht;
         subst ht;
         exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
           (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hmsg))
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp htr_exp
      unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
      split at hj <;> (try cases hj) <;>
        (refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_;
         rcases hmsg : (s.next tr).getMessageSentAt (j + 1) with _ | m <;> simp [hmsg] at ht;
         subst ht;
         exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
           (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hmsg))

private theorem visStampsLt_of_invertEntryKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace}
    {layout : DY.Libsignal.Composed.Refinement.VisByteLayout}
    (hle : s.next tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    (hlay : layout = .leakRecord ∨ layout = .leakPq true)
    {v : VisEntry} (hv : v ∈ DY.Libsignal.Composed.Refinement.Keygen.invertEntryKg s tr layout) :
    Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.invertEntryKg at hv
  rcases hls : DY.Libsignal.Composed.Refinement.lastSent tr (s.next tr) with _ | w
  · simp [hls] at hv
  · simp only [hls, Option.map_some, Option.toList_some, List.mem_singleton] at hv
    subst hv
    unfold DY.Libsignal.Composed.Refinement.lastSent at hls
    split at hls
    · have hw_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
        (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hls)
      rcases hlay with rfl | rfl <;>
        (refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_;
         rw [List.mem_singleton.mp ht]; exact hw_lt)
    · simp at hls

private theorem matchesEventsAtKeygen_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      tr.Reachable DY.Libsignal.Composed.reachability →
      DY.Libsignal.Composed.Refinement.StepsWF ss tr →
      (runSteps ss tr).length ≤ ts →
      Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr) →
      ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  intro initIds bobBk tr ss evs vis hme
  induction hme with
  | nil _ => intro _ _ _ _ _ hv; cases hv
  | clear _ ih => exact ih
  | @run0 _ _ tr₀ pre₀ ss₀ _ _ _ _ _ _ ih =>
    intro hReach hwf hlen htr
    rw [stepsWF_append_iff_kg] at hwf
    rw [runSteps_append] at hlen htr
    exact ih (runSteps_reachable pre₀ tr₀ hReach hwf.1) hwf.2 hlen htr
  | @run1 _ _ tr₀ pre₀ s₀ ss₀ _ _ _ _ _ hrm _ ih =>
    intro hReach hwf hlen htr v hv
    rw [stepsWF_append_iff_kg] at hwf
    have hReach_pre := runSteps_reachable pre₀ tr₀ hReach hwf.1
    have hReach_s := step_next_reachable_kg hReach_pre hwf.2.1
    have hrun_eq : runSteps (pre₀ ++ s₀ :: ss₀) tr₀ = runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) := by
      rw [runSteps_append]; rfl
    rw [hrun_eq] at hlen htr
    rcases List.mem_append.mp hv with hv₀ | hvs
    · rw [hrm.2.2.2.2.2.2.1] at hv₀
      exact visStampsLt_of_stepView_kg hReach_pre (runSteps_le ss₀ _) hlen htr hv₀
    · exact ih hReach_s hwf.2.2.2 hlen htr v hvs
  | @env _ _ tr₀ pre₀ s₀ ss₀ ev₀ _ _ _ _ hem _ ih =>
    intro hReach hwf hlen htr v hv
    rw [stepsWF_append_iff_kg] at hwf
    have hReach_pre := runSteps_reachable pre₀ tr₀ hReach hwf.1
    have hReach_s := step_next_reachable_kg hReach_pre hwf.2.1
    have hrun_eq : runSteps (pre₀ ++ s₀ :: ss₀) tr₀ = runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) := by
      rw [runSteps_append]; rfl
    rw [hrun_eq] at hlen htr
    rcases List.mem_append.mp hv with hv₀ | hvs
    · cases ev₀ with
      | leak _ _ =>
        rw [hem.2.2.2.1] at hv₀
        exact visStampsLt_of_stepView_kg hReach_pre (runSteps_le ss₀ _) hlen htr hv₀
      | breakDH | breakKEM => rw [hem.2] at hv₀; cases hv₀
      | invertDH _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hv₀
        exact visStampsLt_of_invertEntryKg (runSteps_le ss₀ _) htr (Or.inl rfl) hv₀
      | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hv₀
        exact visStampsLt_of_invertEntryKg (runSteps_le ss₀ _) htr (Or.inr rfl) hv₀
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih hReach_s hwf.2.2.2 hlen htr v hvs

private theorem bytesMatchEntryKeygen_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts)
    {k : DY.Libsignal.Composed.Refinement.VisEventKind} {b : HwBytes} {v : VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    (hv : Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g₂ k b v initIds ↔
      BytesMatchEntryKeygen interp kemKeyGen ks S g₁ k b v initIds := by
  have hγ : ∀ t ∈ v.terms, gamma interp S g₂ t = gamma interp S g₁ t :=
    fun t ht => Symbolic.Swarm.CREF.cbadG2_gamma_eq hga (hv.1 t ht)
  have hkeys := hv.2
  have hmap : v.terms.map (gamma interp S g₂) = v.terms.map (gamma interp S g₁) :=
    List.map_congr_left hγ
  unfold BytesMatchEntryKeygen; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => simp only [hmap]
  | whisper =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [hγ t (by simp [ht])]
  | bundle =>
    cases hts : v.terms with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b1 l2 =>
        cases l2 with
        | nil => rfl
        | cons c1 l3 =>
          cases l3 with
          | nil => rfl
          | cons d1 l4 =>
            cases l4 with
            | nil =>
              simp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
              rw [hγ a (by simp [hts]), hγ b1 (by simp [hts]),
                hγ c1 (by simp [hts]), hγ d1 (by simp [hts])]
            | cons e1 l5 =>
              cases l5 with
              | nil =>
                simp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                  DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
                rw [hγ a (by simp [hts]), hγ b1 (by simp [hts]),
                  hγ c1 (by simp [hts]), hγ d1 (by simp [hts]), hγ e1 (by simp [hts])]
              | cons _ _ => rfl
  | preKeySend =>
    cases hts : v.terms with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b1 l2 =>
        cases l2 with
        | nil => rfl
        | cons c1 l3 =>
          cases l3 with
          | nil =>
            simp only [DY.Libsignal.Composed.Refinement.Keygen.SendMatchesKeygen]
            rw [hγ a (by simp [hts]), hγ b1 (by simp [hts]), hγ c1 (by simp [hts])]
          | cons _ _ => rfl
  | preKeyRecv =>
    cases hts : v.terms with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b1 l2 =>
        cases l2 with
        | nil => rfl
        | cons c1 l3 =>
          cases l3 with
          | nil =>
            simp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen,
              DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen]
            rw [hγ a (by simp [hts]), hγ b1 (by simp [hts]), hγ c1 (by simp [hts])]
          | cons d1 l4 =>
            cases l4 with
            | nil =>
              simp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen,
                DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen]
              rw [hγ a (by simp [hts]), hγ b1 (by simp [hts]),
                hγ c1 (by simp [hts]), hγ d1 (by simp [hts])]
            | cons _ _ => rfl
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun p => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hγ t (by simp [ht])]
    refine and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga (hkeys ek hek)]
  | fresh _ => rfl
  | kyberCoin j =>
    apply and_congr_right; intro _
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [hγ t (by simp [ht])]
  | unconstrained => rfl
  | leakPq pq =>
    cases pq with
    | true =>
      dsimp only [↓reduceIte]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [hγ t (by simp [ht])]
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [hγ t (by simp [ht])]
  | leakRecord =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [hγ t (by simp [ht])]

private theorem recvRepOnKg_transfer {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g₁ ts tr)
    {b : HwBytes} {t : DY.Bytes}
    (ht : t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g₁ tr b) :
    t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g₂ tr b := by
  obtain ⟨hk, hb, hp, hf⟩ := ht
  have hts := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hk
  refine ⟨hk, (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hts).trans hb, hp, fun msg hmsg => ?_⟩
  obtain ⟨hw, hm, hrk, hct, hpq⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hts hmsg
  obtain ⟨h1, h2, h3, h4⟩ := hf msg hmsg
  refine ⟨(Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hw).trans h1,
    (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hm).trans h2, h3, fun m hm' => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := h4 m hm'
  exact ⟨(Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hct).trans e1,
    (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hrk).trans e2,
    (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hpq).trans e3, e4, e5⟩

private theorem preKeyRepOnKeygen_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g₁ ts tr)
    {b : HwBytes} {x : PreKeyRepKg}
    (hx : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g₁ tr b) :
    x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g₂ tr b := by
  obtain ⟨hek, hct, hmsg, hm, p, hp, hfi⟩ := hx
  have h1 := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hek
  have h2 := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hct
  have h3 := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hmsg
  refine ⟨hek, hct, hmsg, ?_, p, hp, ?_⟩
  · obtain ⟨p₀, hp₀, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hm
    exact ⟨p₀, hp₀, by rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga h1]; exact e1,
      by rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga h2]; exact e2,
      by rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga h3]; exact e3, e4, e5, e6, e7, e8⟩
  · obtain ⟨msg, hpm, e1, e2, e8, e3, e4, e7, e5, e6⟩ := hfi
    obtain ⟨hw, hmac, hrk, hct', hpq⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg h3 hpm
    exact ⟨msg, hpm, (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hw).trans e1,
      (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hmac).trans e2, e8,
      (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hct').trans e3,
      (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hrk).trans e4,
      (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hpq).trans e7, e5, e6⟩

private theorem bobDoneBaseKeysKg_stampsLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability) (hlen : tr.length ≤ ts)
    {ek : DY.Bytes} (hek : ek ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDoneBaseKeysKg tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneBaseKeysKg at hek
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
  split at hi
  · rename_i b a ikB ikA spk pqpk opk ek' ct keys hget
    cases hi
    exact Symbolic.Swarm.CREF.g2b_bobDoneEk_stampsLt_of_reachable interp S g ts hReach hlen
      i b a ikB ikA spk pqpk opk ek ct keys hget
  · cases hi

private theorem bobDoneLrBaseKeysKg_stampsLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (hReach : tr.Reachable DY.Libsignal.Composed.reachability) (hlen : tr.length ≤ ts)
    {ek : DY.Bytes} (hek : ek ∈ bobDoneLrBaseKeysKg tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek := by
  unfold bobDoneLrBaseKeysKg at hek
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
  split at hi
  · rename_i b a ikB ikA spk pqpk opk ek' ct keys hget
    split at hi
    · cases hi
      exact Symbolic.Swarm.CREF.g2b_bobDoneEk_stampsLt_of_reachable interp S g ts hReach hlen
        i b a ikB ikA spk pqpk opk ek ct keys hget
    · cases hi
  · cases hi

private theorem freshKyberPreKeyOnKg_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts)
    {tr : ExecTrace} (hReach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hlen : tr.length ≤ ts) {p : PreKeyFields}
    (hf : FreshKyberPreKeyOnKg interp ks S g₁ tr p) :
    FreshKyberPreKeyOnKg interp ks S g₂ tr p := by
  unfold FreshKyberPreKeyOnKg at hf ⊢
  cases hp : p.kyberPreKeyId with
  | none => rw [hp] at hf; exact hf
  | some kid =>
    rw [hp] at hf
    dsimp only at hf ⊢
    by_cases h1 : kid = 1#32
    · simp only [h1, ↓reduceIte] at hf ⊢
      intro ek hek
      rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga (bobDoneLrBaseKeysKg_stampsLt hReach hlen hek)]
      exact hf ek hek
    · simp only [h1, ↓reduceIte] at hf ⊢
      exact hf

private theorem getMessageSentAt_map_gamma_eq_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts)
    {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g₁ ts T) (idx : Nat) :
    (tr.getMessageSentAt idx).map (gamma interp S g₂) =
      (tr.getMessageSentAt idx).map (gamma interp S g₁) := by
  rcases hm : tr.getMessageSentAt idx with _ | m
  · rfl
  · simp only [Option.map_some]
    have hm_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr
      (Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le hle hm)
    exact congrArg some (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hm_lt)

private theorem matchesEventsAtKeygen_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ ts) :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g₁ initIds bobBk tr ss evs vis →
      tr.Reachable DY.Libsignal.Composed.reachability →
      DY.Libsignal.Composed.Refinement.StepsWF ss tr →
      (runSteps ss tr).length ≤ ts →
      MatchesEventsAtKeygen interp kemKeyGen ks S g₂ initIds bobBk tr ss evs vis := by
  have hga := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  intro initIds bobBk tr ss evs vis hme
  induction hme with
  | nil hinv => intro _ _ _; exact .nil hinv
  | clear _ ih => intro hReach hwf hlen; exact .clear (ih hReach hwf hlen)
  | @run0 _ _ tr₀ pre₀ ss₀ _ _ _ hpre hrej _ ih =>
    intro hReach hwf hlen
    rw [stepsWF_append_iff_kg] at hwf
    rw [runSteps_append] at hlen
    exact .run0 hpre hrej (ih (runSteps_reachable pre₀ tr₀ hReach hwf.1) hwf.2 hlen)
  | @run1 initIds₀ bobBk₀ tr₀ pre₀ s₀ ss₀ ev₀ evs₀ v₀ vs₀ hpre hrm hrest ih =>
    intro hReach hwf hlen
    rw [stepsWF_append_iff_kg] at hwf
    have hReach_pre := runSteps_reachable pre₀ tr₀ hReach hwf.1
    have hReach_s := step_next_reachable_kg hReach_pre hwf.2.1
    have hrun_eq : runSteps (pre₀ ++ s₀ :: ss₀) tr₀ = runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) := by
      rw [runSteps_append]; rfl
    rw [hrun_eq] at hlen
    have hReach_end := runSteps_reachable ss₀ _ hReach_s hwf.2.2.2
    have htr_end := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
      interp S g₁ ts hReach_end hlen
    have hle_s : s₀.next (runSteps pre₀ tr₀) ≤ runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) :=
      runSteps_le ss₀ _
    have hle_pre : runSteps pre₀ tr₀ ≤ runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) :=
      DY.Trace.le_trans _ _ _ (step_le_next_kg s₀ _) hle_s
    have hlen_pre : (runSteps pre₀ tr₀).length ≤ ts :=
      Nat.le_trans (DY.Trace.length_le _ _ hle_pre) hlen
    have htr_pre := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
      interp S g₁ ts hReach_pre hlen_pre
    obtain ⟨hcls, hparty, hfits, hpeer, hok, hexit, hvis_eq,
      inp, drs, outs, hsplit, hinp, hdrs, houts, hrf, hpf⟩ := hrm
    have hv₀_lt : ∀ v ∈ v₀, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v :=
      fun v hv => visStampsLt_of_stepView_kg hReach_pre hle_s hlen htr_end (hvis_eq ▸ hv)
    have hinp_lt := hv₀_lt inp (by rw [hsplit]; exact List.mem_cons_self ..)
    have hdrs_lt : ∀ d ∈ drs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts d :=
      fun d hd => hv₀_lt d (by rw [hsplit]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hd))
    have houts_lt : ∀ o ∈ outs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts o :=
      fun o ho => hv₀_lt o (by rw [hsplit]; exact List.mem_cons_of_mem _ (List.mem_append_right _ ho))
    refine .run1 hpre ⟨hcls, hparty, hfits, hpeer, hok, hexit, hvis_eq, inp, drs, outs, hsplit,
      (bytesMatchEntryKeygen_transfer hga hinp_lt).mpr hinp, ?_, ?_, ?_, ?_⟩
      (ih hReach_s hwf.2.2.2 hlen)
    · obtain ⟨pieces, hne, hpref, hF2⟩ := hdrs
      refine ⟨pieces, hne, hpref, ?_⟩
      clear hne hpref hsplit
      induction hF2 with
      | nil => exact .nil
      | @cons p d ps ds hbm _ ihF =>
        exact .cons
          ((bytesMatchEntryKeygen_transfer hga (hdrs_lt d List.mem_cons_self)).mpr hbm)
          (ihF fun d' hd' => hdrs_lt d' (List.mem_cons_of_mem _ hd'))
    · unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts ⊢
      cases he : ev₀.exit with
      | none => rw [he] at houts; exact houts
      | some co =>
        rcases co with ⟨code, out⟩
        rw [he] at houts
        cases code with
        | zero =>
          cases hcmd : ev₀.cmd <;> simp only [hcmd] at houts ⊢
          · exact houts
          · exact houts
          · obtain ⟨v, rfl, hbm⟩ := houts
            exact ⟨v, rfl, (bytesMatchEntryKeygen_transfer hga (houts_lt v List.mem_cons_self)).mpr hbm⟩
          · obtain ⟨v, rfl, hbm⟩ := houts
            exact ⟨v, rfl, (bytesMatchEntryKeygen_transfer hga (houts_lt v List.mem_cons_self)).mpr hbm⟩
        | succ _ => exact houts
    · unfold DY.Libsignal.Composed.Refinement.Keygen.ReadsFaithfullyKeygen at hrf ⊢
      cases hl : inp.layout with
      | whisper =>
        rw [hl] at hrf
        cases hts : inp.terms with
        | nil => trivial
        | cons t l =>
          cases l with
          | nil =>
            cases hb : ev₀.input with
            | nil => trivial
            | cons tag body =>
              rw [hts, hb] at hrf; dsimp only at hrf
              exact recvRepOnKg_transfer hga htr_pre hrf
          | cons _ _ => trivial
      | preKeyRecv =>
        rw [hl] at hrf
        cases hts : inp.terms with
        | nil => trivial
        | cons ek l1 =>
          cases l1 with
          | nil => trivial
          | cons ct l2 =>
            cases l2 with
            | nil => trivial
            | cons msg l3 =>
              rw [hts] at hrf; dsimp only at hrf
              exact preKeyRepOnKeygen_transfer hga htr_pre hrf
      | preKeyInner _ =>
        rw [hl] at hrf
        cases hts : inp.terms with
        | nil => trivial
        | cons t l =>
          cases l with
          | nil =>
            rw [hts] at hrf; dsimp only at hrf
            intro p hp
            exact recvRepOnKg_transfer hga htr_pre (hrf p hp)
          | cons _ _ => trivial
      | single | bundle | preKeySend | fresh _ | kyberCoin _ | unconstrained
      | leakPq _ | leakRecord => trivial
    · intro p hp
      have hpf' := hpf p hp
      cases hs : s₀ with
      | bobStart _ _ _ _ _ _ _ =>
        rw [hs] at hpf'; dsimp only at hpf' ⊢
        refine ⟨hpf'.1, freshKyberPreKeyOnKg_transfer hga hReach_pre hlen_pre hpf'.2.1,
          hpf'.2.2.1, hpf'.2.2.2⟩
      | messageDecrypt _ _ _ _ _ =>
        rw [hs] at hpf'; dsimp only at hpf' ⊢
        obtain ⟨hact, ek, hek_mem, hek_eq⟩ := hpf'
        exact ⟨hact, ek, hek_mem, by
          rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga
            (bobDoneBaseKeysKg_stampsLt hReach_pre hlen_pre hek_mem)]
          exact hek_eq⟩
      | messageDecryptSkipped _ _ _ _ _ _ =>
        rw [hs] at hpf'; dsimp only at hpf' ⊢
        obtain ⟨hact, ek, hek_mem, hek_eq⟩ := hpf'
        exact ⟨hact, ek, hek_mem, by
          rw [Symbolic.Swarm.CREF.cbadG2_gamma_eq hga
            (bobDoneBaseKeysKg_stampsLt hReach_pre hlen_pre hek_mem)]
          exact hek_eq⟩
      | _ => trivial
  | @env initIds₀ bobBk₀ tr₀ pre₀ s₀ ss₀ ev₀ evs₀ v₀ vs₀ hpre hem hrest ih =>
    intro hReach hwf hlen
    rw [stepsWF_append_iff_kg] at hwf
    have hReach_pre := runSteps_reachable pre₀ tr₀ hReach hwf.1
    have hReach_s := step_next_reachable_kg hReach_pre hwf.2.1
    have hrun_eq : runSteps (pre₀ ++ s₀ :: ss₀) tr₀ = runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) := by
      rw [runSteps_append]; rfl
    rw [hrun_eq] at hlen
    have hReach_end := runSteps_reachable ss₀ _ hReach_s hwf.2.2.2
    have htr_end := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
      interp S g₁ ts hReach_end hlen
    have hle_s : s₀.next (runSteps pre₀ tr₀) ≤ runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) :=
      runSteps_le ss₀ _
    have hle_pre : runSteps pre₀ tr₀ ≤ runSteps ss₀ (s₀.next (runSteps pre₀ tr₀)) :=
      DY.Trace.le_trans _ _ _ (step_le_next_kg s₀ _) hle_s
    refine .env hpre ?_ (ih hReach_s hwf.2.2.2 hlen)
    cases ev₀ with
    | leak p k =>
      obtain ⟨hcls, hlk, hp, hvis_eq, v, hv_eq, hbm⟩ := hem
      have hv_lt := visStampsLt_of_stepView_kg hReach_pre hle_s hlen htr_end
        (hvis_eq ▸ hv_eq ▸ List.mem_cons_self ..)
      exact ⟨hcls, hlk, hp, hvis_eq, v, hv_eq, (bytesMatchEntryKeygen_transfer hga hv_lt).mpr hbm⟩
    | breakDH => exact hem
    | breakKEM => exact hem
    | invertDH pk sk =>
      obtain ⟨h, hs, hok, hget, hvis_eq, v, hv_eq, hbm⟩ := hem
      have hv_lt := visStampsLt_of_invertEntryKg hle_s htr_end (Or.inl rfl)
        (hvis_eq ▸ hv_eq ▸ List.mem_cons_self ..)
      exact ⟨h, hs, hok, (getMessageSentAt_map_gamma_eq_kg hga hle_pre htr_end h).trans hget,
        hvis_eq, v, hv_eq, (bytesMatchEntryKeygen_transfer hga hv_lt).mpr hbm⟩
    | invertKEM pk sk =>
      obtain ⟨h, hs, hok, hget, hvis_eq, v, hv_eq, hbm⟩ := hem
      have hv_lt := visStampsLt_of_invertEntryKg hle_s htr_end (Or.inr rfl)
        (hvis_eq ▸ hv_eq ▸ List.mem_cons_self ..)
      exact ⟨h, hs, hok, (getMessageSentAt_map_gamma_eq_kg hga hle_pre htr_end h).trans hget,
        hvis_eq, v, hv_eq, (bytesMatchEntryKeygen_transfer hga hv_lt).mpr hbm⟩
    | registerCorrupt _ _ => exact False.elim hem

/-! ### 6.3 `MatchesEventsAtKeygen` Snoc and `ReadCollisionKeygen` Transfer & Snoc -/

private def stepBundleIdsKg (initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg) :
    CliEventKg → Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg
  | .run ev =>
    match ev.exit with
    | some (0, _) => DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds ev
    | _ => initIds
  | .env _ => initIds
  | .clear _ => initIds

private theorem nextBobBaseKeyKg_of_runRejected (ks : KeygenSetup) (bobBk : Option HwBytes)
    {ev : RunEvent} (hrej : RunRejectedKg ev) :
    nextBobBaseKeyKg ks bobBk (.run ev) = bobBk := by
  unfold nextBobBaseKeyKg; dsimp only
  cases he : ev.exit with
  | none => rfl
  | some co =>
    rcases co with ⟨code, out⟩
    cases code with
    | zero => exact False.elim (hrej out he)
    | succ _ => rfl

private theorem stepBundleIdsKg_of_runRejected
    (initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg)
    {ev : RunEvent} (hrej : RunRejectedKg ev) :
    stepBundleIdsKg initIds (.run ev) = initIds := by
  unfold stepBundleIdsKg; dsimp only
  cases he : ev.exit with
  | none => rfl
  | some co =>
    rcases co with ⟨code, out⟩
    cases code with
    | zero => exact False.elim (hrej out he)
    | succ _ => rfl

private theorem stepBundleIdsKg_of_exit0
    (initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg)
    {ev : RunEvent} {out : HwBytes} (hex : ev.exit = some (0, out)) :
    stepBundleIdsKg initIds (.run ev) =
      DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds ev := by
  simp [stepBundleIdsKg, hex]

private theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEventKg} {ev : RunEvent} {vis v : List VisEntry}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
      (runSteps pre (runSteps ss tr)) s ev v
      (evs.foldl stepBundleIdsKg initIds) (evs.foldl (nextBobBaseKeyKg ks) bobBk)) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ pre ++ [s])
      (evs ++ [.run ev]) (vis ++ v) := by
  induction hme with
  | @nil initIds₀ bobBk₀ tr₀ ss₀ hinv =>
    have hpre' : ∀ x ∈ ss₀ ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hinv x) (hpre x)
    have hrm' : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
        (runSteps (ss₀ ++ pre) tr₀) s ev v initIds₀ bobBk₀ := by
      simpa only [runSteps_append, List.foldl_nil] using hrm
    have h0 := MatchesEventsAtKeygen.run1 hpre' hrm'
      (MatchesEventsAtKeygen.nil (ss := []) (fun _ hx => by cases hx))
    simpa [List.append_assoc] using h0
  | @run1 initIds₀ bobBk₀ tr₀ pre₀ s₀ ss' ev₀ evs' v₀ vs' hpre₀ hrm₀ _ ih =>
    obtain ⟨out₀, hex₀⟩ := hrm₀.2.2.2.2.2.1
    have hrm' : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
        (runSteps pre (runSteps ss' (s₀.next (runSteps pre₀ tr₀)))) s ev v
        (evs'.foldl stepBundleIdsKg
          (DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg initIds₀ ev₀))
        (evs'.foldl (nextBobBaseKeyKg ks) (nextBobBaseKeyKg ks bobBk₀ (.run ev₀))) := by
      simpa only [runSteps_append, runSteps, List.foldl_cons,
        stepBundleIdsKg_of_exit0 initIds₀ hex₀] using hrm
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.run1 hpre₀ hrm₀ (ih hrm')
  | @run0 initIds₀ bobBk₀ tr₀ pre₀ ss' ev₀ evs' vs' hpre₀ hrej₀ _ ih =>
    have hrm' : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
        (runSteps pre (runSteps ss' (runSteps pre₀ tr₀))) s ev v
        (evs'.foldl stepBundleIdsKg initIds₀) (evs'.foldl (nextBobBaseKeyKg ks) bobBk₀) := by
      simpa only [runSteps_append, List.foldl_cons,
        stepBundleIdsKg_of_runRejected initIds₀ hrej₀,
        nextBobBaseKeyKg_of_runRejected ks bobBk₀ hrej₀] using hrm
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.run0 hpre₀ hrej₀ (ih hrm')
  | @env initIds₀ bobBk₀ tr₀ pre₀ s₀ ss' ev₀ evs' v₀ vs' hpre₀ hem₀ _ ih =>
    have hrm' : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
        (runSteps pre (runSteps ss' (s₀.next (runSteps pre₀ tr₀)))) s ev v
        (evs'.foldl stepBundleIdsKg initIds₀) (evs'.foldl (nextBobBaseKeyKg ks) bobBk₀) := by
      simpa only [runSteps_append, runSteps, List.foldl_cons, stepBundleIdsKg,
        nextBobBaseKeyKg] using hrm
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.env hpre₀ hem₀ (ih hrm')
  | @clear initIds₀ bobBk₀ tr₀ ss' p₀ evs' vs' _ ih =>
    have hrm' : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g
        (runSteps pre (runSteps ss' tr₀)) s ev v
        (evs'.foldl stepBundleIdsKg initIds₀)
        (evs'.foldl (nextBobBaseKeyKg ks) (nextBobBaseKeyKg ks bobBk₀ (.clear p₀))) := by
      simpa only [List.foldl_cons, stepBundleIdsKg] using hrm
    simpa only [List.cons_append] using MatchesEventsAtKeygen.clear (ih hrm')

private def nonInvisibleCount (ss : List Step) : Nat :=
  (ss.filter fun s => decide (s.cls ≠ .invisible)).length

private def eventVisibleCount (evs : List CliEventKg) : Nat :=
  (evs.filter fun
    | .run ev => match ev.exit with | some (0, _) => true | _ => false
    | .env _ => true
    | .clear _ => false).length

private theorem nonInvisibleCount_append (xs ys : List Step) :
    nonInvisibleCount (xs ++ ys) = nonInvisibleCount xs + nonInvisibleCount ys := by
  simp [nonInvisibleCount, List.filter_append]

private theorem nonInvisibleCount_of_invisible {ss : List Step}
    (h : ∀ s ∈ ss, s.cls = .invisible) : nonInvisibleCount ss = 0 := by
  unfold nonInvisibleCount
  rw [List.filter_eq_nil_iff.mpr (fun s hs => by simp [h s hs])]
  rfl

private theorem nonInvisibleCount_eq_eventVisibleCount {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      nonInvisibleCount ss = eventVisibleCount evs := by
  intro initIds bobBk tr ss evs vis hme
  induction hme with
  | nil hinv => exact nonInvisibleCount_of_invisible hinv
  | clear _ ih => simpa [eventVisibleCount] using ih
  | @run0 _ _ _ pre₀ ss₀ ev₀ evs₀ _ hpre hrej _ ih =>
    rw [nonInvisibleCount_append, nonInvisibleCount_of_invisible hpre, Nat.zero_add, ih]
    unfold eventVisibleCount
    rw [List.filter_cons]
    cases he : ev₀.exit with
    | none => simp [he]
    | some co =>
      rcases co with ⟨code, out⟩
      cases code with
      | zero => exact False.elim (hrej out he)
      | succ _ => simp [he]
  | @run1 _ _ _ pre₀ s₀ ss₀ ev₀ evs₀ _ _ hpre hrm _ ih =>
    obtain ⟨out₀, hex₀⟩ := hrm.2.2.2.2.2.1
    rw [nonInvisibleCount_append, nonInvisibleCount_of_invisible hpre, Nat.zero_add]
    have hcls : decide (s₀.cls ≠ .invisible) = true := by
      simp [hrm.1]
    have hlhs : nonInvisibleCount (s₀ :: ss₀) = nonInvisibleCount ss₀ + 1 := by
      unfold nonInvisibleCount
      rw [List.filter_cons, hcls]; rfl
    have hrhs : eventVisibleCount (.run ev₀ :: evs₀) = eventVisibleCount evs₀ + 1 := by
      unfold eventVisibleCount
      rw [List.filter_cons]; simp [hex₀]
    rw [hlhs, hrhs, ih]
  | @env _ _ _ pre₀ s₀ ss₀ ev₀ evs₀ _ _ hpre hem _ ih =>
    rw [nonInvisibleCount_append, nonInvisibleCount_of_invisible hpre, Nat.zero_add]
    have hcls : decide (s₀.cls ≠ .invisible) = true := by
      cases ev₀ with
      | leak _ _ => simp [hem.1]
      | breakDH => simp [hem.1, Step.cls]
      | breakKEM => simp [hem.1, Step.cls]
      | invertDH _ _ => obtain ⟨_, rfl, _⟩ := hem; simp [Step.cls]
      | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hem; simp [Step.cls]
      | registerCorrupt _ _ => exact False.elim hem
    have hlhs : nonInvisibleCount (s₀ :: ss₀) = nonInvisibleCount ss₀ + 1 := by
      unfold nonInvisibleCount
      rw [List.filter_cons, hcls]; rfl
    have hrhs : eventVisibleCount (.env ev₀ :: evs₀) = eventVisibleCount evs₀ + 1 := by
      unfold eventVisibleCount
      rw [List.filter_cons]; rfl
    rw [hlhs, hrhs, ih]

private theorem setupTraceN_length_ge_22 (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    22 ≤ (setupTraceN ks).length := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hrA := runs_registerIdentity_a ks.alice
  have hrB := runs_registerIdentity_b hNe
  have hst4_2 : (setupTr2 ks.alice ks.bob).at? 4 =
      some (StE ks.alice { kind := .identity, sk := randTerm 0 32 }) :=
    trace_at?_of_le setupTr2_le_step (setupTr1_at?_4 ks.alice)
  have hst9_2 := setupTr2_at?_9 ks.alice ks.bob
  obtain ⟨tr3, hr3, he3, hlen3, _, _, _⟩ := runs_genSignedPrekey_full hst9_2
  obtain ⟨tr4, hr4, he4, hlen4, _, _, _, _⟩ :=
    runs_genPQPrekey_full (trace_at?_of_le he3 hst9_2)
  obtain ⟨tr5, hr5, he5, _, _⟩ :=
    runs_genPrekeyPairs_full (trace_at?_of_le (traceExtends_trans he3 he4) hst9_2) ks.nB
  have hst4_5 := trace_at?_of_le (traceExtends_trans he3 (traceExtends_trans he4 he5)) hst4_2
  obtain ⟨tr6, hr6, he6, _, _, _, _⟩ := runs_genSignedPrekey_full hst4_5
  obtain ⟨tr7, hr7, he7, _, _, _, _, _⟩ := runs_genPQPrekey_full (trace_at?_of_le he6 hst4_5)
  obtain ⟨tr8, hr8, he8, _, _⟩ :=
    runs_genPrekeyPairs_full (trace_at?_of_le (traceExtends_trans he6 he7) hst4_5) ks.nA
  have hrun : Runs (setupActN ks.alice ks.bob ks.nA ks.nB) Trace.nil () tr8 := by
    unfold setupActN
    exact Runs.bind hrA (Runs.bind hrB (Runs.bind hr3 (Runs.bind hr4
      (Runs.bind hr5 (Runs.bind hr6 (Runs.bind hr7 hr8))))))
  have htr : setupTraceN ks = tr8 := hrun.2
  rw [htr]
  have he48 := traceExtends_trans he5 (traceExtends_trans he6 (traceExtends_trans he7 he8))
  have hlen2 : (setupTr2 ks.alice ks.bob).length = 10 := setupTr2_len ks.alice ks.bob
  have hle48 : tr4.length ≤ tr8.length := DY.Trace.length_le _ _ he48
  omega

private theorem prefixTermsKeygen_stampsLt (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    {tr : ExecTrace} {vis : List VisEntry} {n : Nat}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) (hlen : tr.length ≤ n)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g n v) :
    ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g n t := by
  let r₀ := syntheticSetupKg ks (keygenLrKyberSeed ks.coinsB) none
  have hst_r₀ : (DY.Libsignal.Composed.Refinement.setupTrace r₀).length = 22 := by
    rw [Symbolic.Swarm.CREF.TR.setupTrace_eq r₀ hwf.1]
    simp [r₀, syntheticSetupKg, Symbolic.Swarm.CREF.TR.setupTr4, Symbolic.Swarm.CREF.TR.setupTr3,
      setupTr2, setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hlen22 := setupTraceN_length_ge_22 ks hwf
  have hsub : ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      t ∈ DY.Libsignal.Composed.Refinement.prefixTerms r₀ tr vis := by
    intro t ht
    simp only [DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen,
      DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen,
      DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg,
      DY.Libsignal.Composed.Refinement.Keygen.storedSecretsKg,
      DY.Libsignal.Composed.Refinement.Keygen.storedStatesN,
      DY.Libsignal.Composed.Refinement.prefixTerms,
      DY.Libsignal.Composed.Refinement.principalTerms,
      DY.Libsignal.Composed.Refinement.plaintextTerms,
      DY.Libsignal.Composed.Refinement.storedSecrets,
      DY.Libsignal.Composed.Refinement.storedStates,
      List.mem_append, List.mem_map, List.mem_filterMap] at ht ⊢
    rcases ht with ((hsend | ⟨ls, ⟨j, hj, hget⟩, rfl⟩) | hsec) | hpt
    · exact Or.inl (Or.inl (Or.inl hsend))
    · refine Or.inl (Or.inl (Or.inr ⟨ls, ⟨j, ?_, hget⟩, rfl⟩))
      unfold newIndices at hj ⊢
      simp only [List.mem_range', one_mul] at hj ⊢
      obtain ⟨k, hk, rfl⟩ := hj
      exact ⟨(setupTraceN ks).length - 22 + k, by omega, by rw [hst_r₀]; omega⟩
    · exact Or.inl (Or.inr hsec)
    · exact Or.inr hpt
  exact fun t ht => Symbolic.Swarm.CREF.cbadG2_stampsLt_prefixTerms interp S g r₀
    hreach hlen hvis t (hsub t ht)

private theorem stateStampsLt_availableStatesKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ks : KeygenSetup} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hls
  simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at hj
  obtain ⟨e, he, rfl⟩ := hj
  exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr he

private theorem honestKeysOfKg_sent :
    ∀ (ss : List Step) (tr : ExecTrace) (u : DY.Bytes),
      u ∈ DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg tr ss →
      ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg] at hu
  | s :: ss, tr, u, hu => by
    unfold DY.Libsignal.Composed.Refinement.Keygen.honestKeysOfKg Step.publishedSpqrKey? at hu
    rcases List.mem_append.mp hu with hu | hu
    · refine ⟨DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr,
        Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le (runSteps_le ss (s.next tr)) ?_⟩
      cases s with
      | messageEncrypt me stateIdx coinsLen pqIdx =>
        by_cases hpq : pqIdx = DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx tr
        · simp [hpq] at hu
        · simp only [hpq, ↓reduceIte] at hu
          rcases hm : (Step.next (.messageEncrypt me stateIdx coinsLen pqIdx) tr).getMessageSentAt
              (DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr) with _ | m <;>
            simp [hm] at hu
          subst hu; rfl
      | _ => simp at hu
    · exact honestKeysOfKg_sent ss (s.next tr) u hu

private theorem honestSaltsOfKeygen_stampsLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ss : List Step}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss)) :
    ∀ s ∈ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts s := by
  intro s hs
  unfold DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_zeroKey interp S g ts
  · obtain ⟨k, hk⟩ := honestKeysOfKg_sent ss (setupTraceN ks) s hs
    exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

private theorem stampsLt_whisperTrialsKeygen {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hstates : ∀ st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr,
      Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st)
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    ∀ ctx ∈ DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g tr msg,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ctx.peerIk ∧
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ctx.myIk ∧
      (∀ u ∈ ctx.extra, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts u) ∧
      (∀ k ∈ ctx.ownSalts, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts k) ∧
      (∀ seed, ctx.seed? = some seed →
        Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts seed) := by
  have hown : ∀ st k,
      k ∈ DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen ks tr st msg →
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts k := by
    intro st k hk
    unfold DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen at hk
    obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hk
    exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_spqrRecvKey_pack interp S g ts
      ⟨st'.spqr, msg.pqRatchet⟩).mpr
      ⟨(hstates st' (List.mem_filter.mp hst').1).2.2.2.2.2.1, hmsg.2.2.2.2⟩
  intro ctx hctx
  unfold DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen at hctx
  split at hctx
  · obtain ⟨st, hst, hctx⟩ := List.mem_flatMap.mp hctx
    have hst_lt := hstates st hst
    rcases List.mem_append.mp hctx with hch | hsk
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hch
      have hc_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts c.chainKey := by
        rcases List.mem_append.mp hc_mem with hc1 | hc2
        · exact (hst_lt.2.2.2.2.2.2 c (List.mem_filter.mp hc1).1).2
        · cases hf : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with
          | some _ => rw [hf] at hc2; cases hc2
          | none =>
            rw [hf] at hc2
            cases hr : DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState msg.ratchetKey with
            | none => rw [hr] at hc2; cases hc2
            | some p =>
              rw [hr] at hc2
              simp only [List.mem_singleton] at hc2; subst hc2
              unfold DY.Libsignal.TripleRatchet.recvHalfStep at hr
              split at hr
              · cases hr
              · injection hr with hp; rw [← hp]
                exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_createChain
                  hst_lt.2.2.1 hmsg.2.2.1 hst_lt.2.2.2.1).2
      cases hcmk : consumeMessageKey c msg.counter with
      | none =>
        refine ⟨hst_lt.2.1, hst_lt.1, (fun u hu => by rw [List.mem_singleton.mp hu]; exact hc_lt),
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | some p =>
        rcases p with ⟨seed, c'⟩
        have hseed_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts seed ∧
            Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts c'.chainKey := by
          unfold consumeMessageKey at hcmk
          split at hcmk
          · cases hcmk
          · split at hcmk
            · cases hcmk
            · split at hcmk
              · cases hcmk
              · simp only [Option.some.injEq, Prod.mk.injEq] at hcmk
                rcases hcmk with ⟨rfl, rfl⟩
                have hck := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_chainKeyAt
                  (msg.counter.toNat - c.index.toNat) hc_lt
                exact ⟨(Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kdfCk hck).2,
                  (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kdfCk hck).1⟩
        refine ⟨hst_lt.2.1, hst_lt.1, fun u hu => ?_, fun k hk => hown st k hk,
          (fun s hs => by simp only [Option.some.injEq] at hs; subst hs; exact hseed_lt.1)⟩
        rcases List.mem_append.mp hu with hu | hu
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hc_lt
          · exact hseed_lt.2
        · unfold skippedSeeds at hu
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
          exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kdfCk
            (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_chainKeyAt j hc_lt)).2
    · obtain ⟨i, hi_r, hi_eq⟩ := List.mem_filterMap.mp hsk
      cases hget : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rw [hget] at hi_eq; cases hi_eq
      | some ev =>
        rw [hget] at hi_eq
        cases ev <;> (try cases hi_eq)
        rename_i s pk ctr seed rIdx src
        dsimp only at hi_eq
        split at hi_eq
        · injection hi_eq with hctx_eq; subst hctx_eq
          have hsk_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr
            i s pk ctr seed rIdx src (List.mem_range.mp hi_r) hget
          refine ⟨hst_lt.2.1, hst_lt.1, (fun _ h => by cases h), fun k hk => ?_,
            (fun s' hs' => by simp only [Option.some.injEq] at hs'; subst hs'; exact hsk_lt.1)⟩
          split at hk
          · exact hown st k hk
          · cases hk
        · cases hi_eq
  · cases hctx

private theorem whisperTrialsKeygen_congr_gamma {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {tr : ExecTrace}
    {msg : TRSignalMsg}
    (hrk : gamma interp S g₂ msg.ratchetKey = gamma interp S g₁ msg.ratchetKey)
    (hrec : ∀ st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr,
      ∀ c ∈ st.toDRState.recv, gamma interp S g₂ c.ratchetKey = gamma interp S g₁ c.ratchetKey)
    (hsk : ∀ i < tr.length, ∀ s pk ctr seed rIdx src,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk ctr seed rIdx src) →
      gamma interp S g₂ pk = gamma interp S g₁ pk) :
    DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g₂ tr msg =
      DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g₁ tr msg := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen
  split
  · refine List.flatMap_congr fun st hst => ?_
    dsimp only
    congr 1
    · congr 1
      congr 1
      exact List.filter_congr fun c hc => by rw [hrec st hst c hc, hrk]
    · refine List.filterMap_congr fun i hi => ?_
      cases hget : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | SkippedKeyStored s pk ctr seed rIdx src =>
          dsimp only
          rw [hsk i (List.mem_range.mp hi) s pk ctr seed rIdx src hget, hrk]
        | _ => rfl
  · rfl

private theorem memoCollisionOnKeygen_iff {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {n : Nat}
    (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ n)
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes}
    (hpre : ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ n t)
    (hnew : ∀ t ∈ newTerms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ n t) :
    DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g₂ known tr vis
        newTerms newPts ↔
      DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g₁ known tr vis
        newTerms newPts := by
  have hm : ∀ L : List DY.Bytes,
      (∀ t ∈ L, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ n t) →
      L.flatMap (fun t => (gamma' interp S g₂ t).memo) =
        L.flatMap (fun t => (gamma' interp S g₁ t).memo) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, hga a (hL a List.mem_cons_self),
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
  unfold DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen
  simp only [hm _ hnew, hm _ hpre]

private theorem macTagForgeryOrCollisionKg_congr_gamma {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {known : DY.Bytes → Prop}
    {honest : List DY.Bytes} {msg : TRSignalMsg} {ctxs : List TrialCtxKg}
    (hmac : gamma interp S g₁ msg.mac = gamma interp S g₂ msg.mac)
    (hwire : gamma interp S g₁ msg.wire = gamma interp S g₂ msg.wire)
    (hseed : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed →
      gamma interp S g₁ seed = gamma interp S g₂ seed)
    (hkeys : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed →
      ∀ s ∈ ctx.ownSalts ++ honest,
        let mk := trMsgKeys s seed
        gamma interp S g₁ mk.cipherKey = gamma interp S g₂ mk.cipherKey ∧
        gamma interp S g₁ mk.macKey = gamma interp S g₂ mk.macKey ∧
        gamma interp S g₁ mk.iv = gamma interp S g₂ mk.iv ∧
        gamma interp S g₁ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
          gamma interp S g₂ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire))
    (hw : ∀ peerIk₀ myIk₀ salt₀ seed₀ w,
      msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w →
      gamma interp S g₁ w = gamma interp S g₂ w)
    (h : DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg
      interp S g₁ known honest msg ctxs) :
    DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg
      interp S g₂ known honest msg ctxs := by
  rcases h with ⟨ctx, hctx, seed, hsd, k, hk, hmeq, hnk, hne⟩ |
      ⟨ctx, hctx, seed, hsd, k, hk, hmeq, ctx₀, hctx₀, seed₀, hsd₀, hsne, hdisj⟩
  · left
    have hkk := hkeys ctx hctx seed hsd k (List.mem_append_left _ hk)
    refine ⟨ctx, hctx, seed, hsd, k, hk, by rw [← hkk.2.2.2, ← hmac]; exact hmeq, hnk,
      fun s hs => ?_⟩
    have hks := hkeys ctx hctx seed hsd s (List.mem_append_right _ hs)
    dsimp only
    rw [← hks.1, ← hks.2.1, ← hks.2.2.1, ← hkk.1, ← hkk.2.1, ← hkk.2.2.1]
    exact hne s hs
  · right
    have hkk := hkeys ctx hctx seed hsd k (List.mem_append_left _ hk)
    refine ⟨ctx, hctx, seed, hsd, k, hk, by rw [← hkk.2.2.2, ← hmac]; exact hmeq,
      ctx₀, hctx₀, seed₀, hsd₀,
      by rw [← hseed ctx hctx seed hsd, ← hseed ctx₀ hctx₀ seed₀ hsd₀]; exact hsne, ?_⟩
    rcases hdisj with ⟨s₀, hs₀, hm₀⟩ | ⟨peerIk₀, myIk₀, s₀, w, hterm, hweq⟩
    · left
      have hks₀ := hkeys ctx₀ hctx₀ seed₀ hsd₀ s₀ hs₀
      exact ⟨s₀, hs₀, by rw [← hks₀.2.2.2, ← hmac]; exact hm₀⟩
    · right
      exact ⟨peerIk₀, myIk₀, s₀, w, hterm,
        by rw [← hw peerIk₀ myIk₀ s₀ seed₀ w hterm, ← hwire]; exact hweq⟩

private theorem recvCollisionOnKeygen_transfer {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {t : DY.Bytes}
    (hReach₁ : (runTraceN ks ss₁).Reachable DY.Libsignal.Composed.reachability)
    (hlen₁ : (runTraceN ks ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v)
    (ht : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts t)
    (hcol : DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen
      interp ks S g₁ (runTraceN ks ss₁) vis₁
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) t) :
    DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen
      interp ks S g₂ (runTraceN ks ss₁) vis₁
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) t := by
  let tr₁ := runTraceN ks ss₁
  have hga := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  have htr₁ := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g₁ ts hReach₁ hlen₁
  have hpre := prefixTermsKeygen_stampsLt interp S g₁ ks hwf hReach₁ hlen₁ hvis₁
  have hstates : ∀ st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr₁,
      Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g₁ ts st :=
    fun st hst => stateStampsLt_availableStatesKeygen (ks := ks) htr₁ hst
  have hsalts := honestSaltsOfKeygen_stampsLt (ks := ks) (ss := ss₁) htr₁
  have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr₁
  unfold DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen at hcol ⊢
  cases hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg t with
  | none =>
    simp only [hp] at hcol ⊢
    exact (memoCollisionOnKeygen_iff hga hpre (fun u hu => List.mem_singleton.mp hu ▸ ht)).mpr hcol
  | some msg =>
    simp only [hp] at hcol ⊢
    have hmsg := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht hp
    have htrials := stampsLt_whisperTrialsKeygen (ks := ks) htr₁ hstates hmsg
    have hwt_eq : DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g₂ tr₁ msg =
        DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen interp ks S g₁ tr₁ msg :=
      whisperTrialsKeygen_congr_gamma
        (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hmsg.2.2.1)
        (fun st hst_mem c hc => Symbolic.Swarm.CREF.cbadG2_gamma_eq hga
          ((hstates st hst_mem).2.2.2.2.2.2 c hc).1)
        (fun idx hlt s pk ctr seed rIdx src hget =>
          Symbolic.Swarm.CREF.cbadG2_gamma_eq hga (hsk idx s pk ctr seed rIdx src hlt hget).2)
    rw [hwt_eq]
    have hnew : ∀ u ∈ t :: (DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen
          interp ks S g₁ tr₁ msg).flatMap
          (trialTermsKg (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) msg),
        Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu
        have htr_ctx := htrials ctx hctx
        unfold trialTermsKg at hu_ctx
        rcases List.mem_append.mp hu_ctx with hu_ex | hu_rest
        · exact htr_ctx.2.2.1 u hu_ex
        · revert hu_rest
          cases hseed_eq : ctx.seed? with
          | none => intro h; cases h
          | some seed =>
            dsimp only; intro hu_flat
            obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hu_flat
            exact Symbolic.Swarm.CREF.cbadG2_stampsLt_saltTerms htr_ctx.1 htr_ctx.2.1 hmsg
              (htr_ctx.2.2.2.2 seed hseed_eq) (hsalts salt hsalt) u hu_salt
    rcases hcol with hmemo | hmac
    · exact Or.inl ((memoCollisionOnKeygen_iff hga hpre hnew).mpr hmemo)
    · refine Or.inr ?_
      have hkeys_lt : ∀ ctx ∈ DY.Libsignal.Composed.Refinement.Keygen.whisperTrialsKeygen
            interp ks S g₁ tr₁ msg,
          ∀ seed, ctx.seed? = some seed →
          ∀ s ∈ ctx.ownSalts ++ DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁,
            let mk := trMsgKeys s seed
            Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts mk.cipherKey ∧
            Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts mk.macKey ∧
            Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts mk.iv ∧
            Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts
              (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) := by
        intro ctx hctx seed hseed s hs
        have htr_ctx := htrials ctx hctx
        have hs_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts s := by
          rcases List.mem_append.mp hs with hs_own | hs_hon
          · exact htr_ctx.2.2.2.1 s hs_own
          · exact hsalts s hs_hon
        obtain ⟨hc_lt, hm_lt, hi_lt⟩ :=
          Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_trMsgKeys hs_lt (htr_ctx.2.2.2.2 seed hseed)
        exact ⟨hc_lt, hm_lt, hi_lt,
          Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_computeMac hm_lt htr_ctx.1 htr_ctx.2.1 hmsg.1⟩
      exact macTagForgeryOrCollisionKg_congr_gamma
        (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hmsg.2.1).symm
        (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hmsg.1).symm
        (fun ctx hctx seed hseed =>
          (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga ((htrials ctx hctx).2.2.2.2 seed hseed)).symm)
        (fun ctx hctx seed hseed s hs =>
          let ⟨hc, hm, hi, hcm⟩ := hkeys_lt ctx hctx seed hseed s hs
          ⟨(Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hc).symm,
           (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hm).symm,
           (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hi).symm,
           (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hcm).symm⟩)
        (fun peerIk₀ myIk₀ salt₀ seed₀ w hterm => by
          have hmac_lt := hmsg.2.1
          rw [hterm] at hmac_lt
          exact (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga
            (Symbolic.Swarm.CREF.stampsLt_wire_of_computeMac hmac_lt)).symm)
        hmac

private theorem kyberMismatchOnKeygen_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : Symbolic.Swarm.CREF.CBadGammaAgree interp S g₁ g₂ ts)
    {p : PreKeyFields} {x : PreKeyRepKg}
    (hct : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts x.ct)
    (hkm : KyberMismatchOnKeygen interp kemKeyGen ks S g₁ p x) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g₂ p x := by
  obtain ⟨kid, pqskTerm, seed, eTerm, ct_b, ss_b, hkid, hpq, hseed, hct_eq, he_len, hct_p, henc, hdec⟩ := hkm
  rw [hct_eq, Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_fst_eq_pack] at hct
  have he_st := ((Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kemEncap_pack interp S g₁ ts
    ⟨DY.PQKem.kemPk pqskTerm, eTerm⟩).mp hct).2
  have hγe := Symbolic.Swarm.CREF.cbadG2_gamma_eq hga he_st
  rw [← hγe] at he_len henc
  exact ⟨kid, pqskTerm, seed, eTerm, ct_b, ss_b, hkid, hpq, hseed, hct_eq, he_len, hct_p, henc, hdec⟩

private theorem stepReadsCollisionOnKeygen_transfer {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {input : HwBytes} {m : Step}
    (hReach₁ : (runTraceN ks ss₁).Reachable DY.Libsignal.Composed.reachability)
    (hlen₁ : (runTraceN ks ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g₁ ts v)
    (hcol : DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
      interp kemKeyGen ks S g₁ (runTraceN ks ss₁) vis₁
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) input m) :
    DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
      interp kemKeyGen ks S g₂ (runTraceN ks ss₁) vis₁
      (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss₁) input m := by
  have htr₁ := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g₁ ts hReach₁ hlen₁
  have hga := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  cases m <;> simp only [DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen] at hcol ⊢
  case messageDecrypt =>
    obtain ⟨b, t, hrb, hsent, hrc⟩ := hcol
    exact ⟨b, t, hrb, hsent, recvCollisionOnKeygen_transfer hwf hfr hReach₁ hlen₁ hvis₁
      (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hsent) hrc⟩
  case messageDecryptSkipped =>
    obtain ⟨b, t, hrb, hsent, hrc⟩ := hcol
    exact ⟨b, t, hrb, hsent, recvCollisionOnKeygen_transfer hwf hfr hReach₁ hlen₁ hvis₁
      (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hsent) hrc⟩
  case bobStart =>
    obtain ⟨p, ek, ct, msg, hp, hek, hct, hmsg, hkm⟩ := hcol
    have hct_st : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ ts (⟨ek, ct, msg⟩ : PreKeyRepKg).ct :=
      Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hct
    exact ⟨p, ek, ct, msg, hp, hek, hct, hmsg, kyberMismatchOnKeygen_of_gammaAgree hga hct_st hkm⟩

private theorem list_append_cons_split_kg {α : Type} :
    ∀ (xs ys s1 s2 : List α) (m : α),
      xs ++ ys = s1 ++ m :: s2 →
      (∃ t, xs = s1 ++ m :: t) ∨ (∃ pre₁, s1 = xs ++ pre₁ ∧ ys = pre₁ ++ m :: s2)
  | [], ys, s1, s2, m, h => Or.inr ⟨s1, rfl, h⟩
  | x :: xs, ys, [], s2, m, h => by
    injection h with h1 h2; subst h1
    exact Or.inl ⟨xs, rfl⟩
  | x :: xs, ys, a :: s1, s2, m, h => by
    injection h with h1 h2; subst h1
    rcases list_append_cons_split_kg xs ys s1 s2 m h2 with ⟨t, rfl⟩ | ⟨pre₁, rfl, rfl⟩
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨pre₁, rfl, rfl⟩

private theorem list_append_singleton_eq_append_cons_kg {α : Type}
    {xs : List α} {a : α} {e1 e2 : List α} {b : α}
    (h : xs ++ [a] = e1 ++ b :: e2) :
    (e2 = [] ∧ e1 = xs ∧ b = a) ∨ (∃ e2', e2 = e2' ++ [a] ∧ xs = e1 ++ b :: e2') := by
  cases hrev : e2.reverse with
  | nil =>
    have hnil : e2 = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have h1 := List.append_inj_left' h rfl
    have h2 := List.append_inj_right' h rfl
    injection h2 with hba
    exact Or.inl ⟨rfl, h1.symm, hba.symm⟩
  | cons last init_rev =>
    have he2_eq : e2 = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [he2_eq] at h
    have h' : xs ++ [a] = (e1 ++ b :: init_rev.reverse) ++ [last] := by
      simpa [List.append_assoc] using h
    have h1 := List.append_inj_left' h' rfl
    have h2 := List.append_inj_right' h' rfl
    injection h2 with hla
    subst hla
    exact Or.inr ⟨init_rev.reverse, he2_eq, h1⟩

private theorem not_readCollisionKeygen_snoc_bobStart {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {S : OpaqueSymbolSemantics}
    {g' g_out : Ghost} {ts : Nat} {ss' pre : List Step} {sBob : Step}
    {evs₁ : List CliEventKg} {ev₀ : RunEvent} {vis' : List VisEntry}
    (hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g' g_out ts)
    (hwf' : ModelRunWFN ks ss')
    (hme' : MatchesEventsAtKeygen interp kemKeyGen ks S g' none none (setupTraceN ks) ss' evs₁ vis')
    (hlen' : (runTraceN ks ss').length ≤ ts)
    (hpre_inv : ∀ u ∈ pre, u.cls = .invisible)
    (hpre_no_col : ∀ u ∈ pre, ∀ tr vis salts inp,
      ¬ DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
          interp kemKeyGen ks S g_out tr vis salts inp u)
    (hsBob_no_col : ∀ vis₁,
      ¬ DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen
          interp kemKeyGen ks S g_out (runTraceN ks (ss' ++ pre)) vis₁
          (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks (ss' ++ pre))
          ev₀.input sBob)
    (hnrc' : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g_out (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev₀]) := by
  intro hrc
  obtain ⟨e1, ev, e2, s1, s2, m, vis₁, out, hevs, hss, hrecv, hexit, hme₁, hcol⟩ := hrc
  have hm_nonInv : decide (m.cls ≠ .invisible) = true := by
    cases m <;> simp [DY.Libsignal.Composed.Refinement.Keygen.StepReadsCollisionOnKeygen] at hcol
    all_goals simp [Step.cls]
  have hcnt_ss' : nonInvisibleCount ss' = eventVisibleCount evs₁ :=
    nonInvisibleCount_eq_eventVisibleCount hme'
  have hcnt_s1 : nonInvisibleCount s1 = eventVisibleCount e1 :=
    nonInvisibleCount_eq_eventVisibleCount hme₁
  rw [List.append_assoc] at hss
  rcases list_append_cons_split_kg ss' (pre ++ [sBob]) s1 s2 m hss with
      ⟨t_s, hss_eq⟩ | ⟨pre₁, rfl, hpre_eq⟩
  · have hcnt_lt : nonInvisibleCount s1 < nonInvisibleCount ss' := by
      rw [hss_eq, nonInvisibleCount_append]
      have hm1 : nonInvisibleCount (m :: t_s) = nonInvisibleCount t_s + 1 := by
        unfold nonInvisibleCount; rw [List.filter_cons, hm_nonInv]; rfl
      rw [hm1]; omega
    rcases list_append_singleton_eq_append_cons_kg hevs with
        ⟨rfl, rfl, _⟩ | ⟨e2', _, hevs₁_eq⟩
    · omega
    · have hwf_s1 : DY.Libsignal.Composed.Refinement.StepsWF s1 (setupTraceN ks) :=
        ((stepsWF_append_iff_kg s1 (m :: t_s) (setupTraceN ks)).mp (hss_eq ▸ hwf'.2.2.1)).1
      have hReach_s1 : (runTraceN ks s1).Reachable DY.Libsignal.Composed.reachability :=
        runSteps_reachable s1 (setupTraceN ks) hwf'.2.1 hwf_s1
      have hle_s1 : runTraceN ks s1 ≤ runTraceN ks ss' := by
        rw [hss_eq]; unfold runTraceN; rw [runSteps_append]; exact runSteps_le _ _
      have hlen_s1 : (runTraceN ks s1).length ≤ ts :=
        Nat.le_trans (DY.Trace.length_le _ _ hle_s1) hlen'
      have htr_s1 := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
        interp S g_out ts hReach_s1 hlen_s1
      have hvis₁_lt := matchesEventsAtKeygen_visStampsLt hme₁ hwf'.2.1 hwf_s1 hlen_s1 htr_s1
      have hfr_sym := cBadSigmaFrame_symm hfr
      have hme₁' := matchesEventsAtKeygen_transfer hfr_sym hme₁ hwf'.2.1 hwf_s1 hlen_s1
      have hcol' := stepReadsCollisionOnKeygen_transfer hwf hfr_sym hReach_s1 hlen_s1 hvis₁_lt hcol
      exact hnrc' ⟨e1, ev, e2', s1, t_s, m, vis₁, out,
        hevs₁_eq, hss_eq, hrecv, hexit, hme₁', hcol'⟩
  · rcases list_append_singleton_eq_append_cons_kg hpre_eq with
        ⟨_, hpre₁_eq, hm_eq⟩ | ⟨_, _, hpre_in⟩
    · subst pre₁; subst m
      have hcnt_eq : nonInvisibleCount (ss' ++ pre) = eventVisibleCount evs₁ := by
        rw [nonInvisibleCount_append, nonInvisibleCount_of_invisible hpre_inv, Nat.add_zero, hcnt_ss']
      rcases list_append_singleton_eq_append_cons_kg hevs with
          ⟨rfl, rfl, hev_run⟩ | ⟨e2', _, hevs₁_eq⟩
      · injection hev_run with hev_eq
        rw [hev_eq] at hcol
        exact hsBob_no_col vis₁ hcol
      · have hcnt_evs₁ : eventVisibleCount evs₁ =
            eventVisibleCount e1 + 1 + eventVisibleCount e2' := by
          rw [hevs₁_eq]
          unfold eventVisibleCount
          rw [List.filter_append, List.filter_cons]
          simp [hexit]; omega
        omega
    · have hm_mem : m ∈ pre := by rw [hpre_in]; simp
      exact hpre_no_col m hm_mem _ _ _ _ hcol

/-! ### 6.4 Single-Step Bob `bobStart` Explanation (`rpkKg_bobStart_step_explains`) -/

private theorem rpkKg_bobStart_step_explains
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks}
    {accepted : List HwBytes} {evs₁ : List CliEventKg}
    {stB : PqParty} {c : CliCallKg} {out : HwBytes} {q : PreKeyFields}
    {kpkId : BitVec 32} {pqskTerm : DY.Bytes} {kseed ct_wire : HwBytes}
    {opkTerm? : Option DY.Bytes} {opkSec? : Option HwBytes}
    (hbob : c.party = ks.bob)
    (hcmd : ∃ peer, c.cmd = .recv peer)
    (hcoins : c.coins.length = 32)
    (hnotActive : ∀ p, DY.Libsignal.PQXDH.Refinement.parsePreKeyWire c.stdin = some p →
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    (hfresh : FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q)
    {x : PreKeyRepKg} {msg : TRSignalMsg} {c_out : RecvChain}
    {spqr_out salt seed pqSalt m : DY.Bytes}
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x)
    (hx_mem : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin)
    (hcan : DY.Libsignal.PQXDH.isCanonicalKey x.ek = true)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg = some msg)
    (hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
      some (seed, c_out))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr
      DY.Libsignal.TripleRatchet.spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
      some (spqr_out, salt))
    (hpq_ak : pqSalt.AttackerKnows (runTraceN ks ss'))
    (hmac : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) msg.wire)
    (hdec : errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m)
    (hm_g : gamma interp (realOpaqueSem interp) g' m = out) :
    let ev : RunEvent := runEventOfKg c (some (0, out))
    ∃ g_out ss_out vis_out,
      ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g_out ss_out vis_out (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks
        (realOpaqueSem interp) g_out ss_out (evs₁ ++ [.run ev]) := by
  intro ev
  let S := realOpaqueSem interp
  let tr0 := runTraceN ks ss'
  let tr1 := (Step.network x.ek).next tr0
  let tr2 := (Step.network x.ct).next tr1
  let tr3 := (Step.network x.msg).next tr2
  let tr4 := (Step.network pqSalt).next tr3
  let pre : List Step := [.network x.ek, .network x.ct, .network x.msg, .network pqSalt]
  let kh := bobKeyHandlesOf kpkId q.preKeyId
  let mh : DY.Libsignal.PQXDH.PreKeyMsgHandles := ⟨tr0.length, tr1.length, tr2.length⟩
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
  have hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g' g_out tr4.length :=
    Symbolic.Swarm.CREF.cBadSigmaFrame_updateFreshAt g' (Nat.le_refl _) 32 c.coins
  have hga := Symbolic.Swarm.CREF.cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  have hReach0 : tr0.Reachable DY.Libsignal.Composed.reachability :=
    runTraceN_reachable_of_explains hex'
  have ⟨hek_ak0, hct_ak0, hmsg_ak0, hmatch0, p_f, hp_f, hfaith0⟩ := hx_mem
  cases hc.parse_eq.symm.trans hp_f
  have ⟨msg_f, hparse_f, _, _, _, _, _, _, _, hver_f⟩ := hfaith0
  rw [hparse] at hparse_f; cases hparse_f
  have hver : msg.version = messageVersion := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change msg.version.toNat = messageVersion.toNat
    rw [hver_f, hc.inner_ver]; rfl
  have hwf_pre : DY.Libsignal.Composed.Refinement.StepsWF (pre ++ [sBob]) tr0 := by
    dsimp only [pre, List.cons_append, List.nil_append, DY.Libsignal.Composed.Refinement.StepsWF]
    refine ⟨step_network_preCond_kg hek_ak0, trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _ hle01 hct_ak0), trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _ (DY.Trace.le_trans _ _ _ hle01 hle12) hmsg_ak0), trivial,
      step_network_preCond_kg (DY.Bytes.AttackerKnows_le _ _ _
        (DY.Trace.le_trans _ _ _ hle01 (DY.Trace.le_trans _ _ _ hle12 hle23)) hpq_ak), trivial,
      step_bobStart_preCond_kg _ _ _ _ _ _ _ _, trivial, trivial⟩
  have hReach4 : tr4.Reachable DY.Libsignal.Composed.reachability :=
    runSteps_reachable pre tr0 hReach0
      ((stepsWF_append_iff_kg pre [sBob] tr0).mp hwf_pre).1
  have htr4_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
    interp S g' tr4.length hReach4 (Nat.le_refl tr4.length)
  have htr0_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
    interp S g' tr4.length hReach0 hlen04
  have hopk_cond : (q.preKeyId = none ∧ opkTerm? = none) ∨
      ∃ j o, q.preKeyId = some j ∧ bobOpkTerm? ks j = some o ∧ opkTerm? = some o := by
    rcases hc.opk_cases with ⟨hp0, ho0, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · exact Or.inl ⟨hp0, ho0⟩
    · refine Or.inr ⟨BitVec.ofNat 32 (oidx + 1), randTerm (22 + 10 * oidx) 32, hp1, ?_, ho1⟩
      have hnat : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.1; omega)]
      exact bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
  obtain ⟨hik4, hspk4, hpq4, hopk4, hreg4, hbobOpk4⟩ :=
    bobKeyHandlesOf_resolves hwf hle_setup4 hc.pqsk_eq hopk_cond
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
    exact trace_at?_of_le
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr4 _) (DY.Trace.append_le _ _)) h4
  have hused4 : ∀ o, opkTerm? = some o →
      opkUsedB ((tr4.append (RndE 32)).append (NetE salt)) ks.bob (DY.DiffieHellman.dhPk o) = false := by
    intro o ho
    have h0 : opkUsedB tr0 ks.bob (DY.DiffieHellman.dhPk o) = false := by
      rcases hc.opk_cases with ⟨_, hnone, _⟩ | ⟨oidx, hoidx, _, hsome, _, hget⟩
      · rw [hnone] at ho; cases ho
      · rw [hsome] at ho; injection ho with ho'; subst ho'
        exact hstepInv.opk_unused_of_present g' ss' vis' hex' hnrc' oidx hoidx ⟨_, hget⟩
    have hrw : ∀ (t : ExecTrace) (msg₀ : DY.Bytes),
        opkUsedB (t.append (NetE msg₀)) ks.bob (DY.DiffieHellman.dhPk o) =
          opkUsedB t ks.bob (DY.DiffieHellman.dhPk o) :=
      fun t msg₀ => Symbolic.Swarm.CREF.bsr_opkUsedB_append_nonEvent rfl
    rw [hrw, Symbolic.Swarm.CREF.bsr_opkUsedB_append_nonEvent rfl, htr4, hrw, htr3, hrw,
      htr2, hrw, htr1, hrw]
    exact h0
  have hbobRuns := Symbolic.Swarm.CREF.Runs.bobStart
    hik4 hspk4 hpq4 hopk4 hreg4 hek4 hct4 hcan rfl hmsg4 hparse hver hlow hcmk hspqr hpqSalt4
    hmac hdec hused4
  obtain ⟨hok_s, hnext_s⟩ := step_bobStart_run_kg hbobRuns
  have hnext_m :
      (DY.Libsignal.Composed.Refinement.Move.bobStart ks.bob ks.alice kh 1 mh pqIdx
        (preKeySpqrIndex q) 3).next tr4 =
      Symbolic.Swarm.CREF.bobStartTr tr4 ks.bob ks.alice
        (Symbolic.Swarm.CREF.bobOut (randTerm 5 32) (randTerm 10 32) pqskTerm opkTerm?
          (DY.DiffieHellman.dhPk (randTerm 0 32)) x.ek x.ct
          (bobHandshakeKeysKg pqskTerm opkTerm? x)) msg c_out spqr_out salt seed pqSalt m :=
    (Symbolic.Swarm.CREF.TR.Runs.bind hbobRuns (Symbolic.Swarm.CREF.TR.Runs.pure () _)).2
  let vBob := DY.Libsignal.Composed.Refinement.stepView sBob tr4
    (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev)
  have hvBob_eq : vBob =
      [⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩,
       ⟨.rng, [randTerm tr4.length 32], .single, none⟩,
       ⟨.accept, [m], .single,
         some (match opkTerm?.map DY.DiffieHellman.dhPk with
           | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append
               (Symbolic.Swarm.CREF.TR.EvE (.OPKUsed ks.bob opkPk))
           | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩] := by
    dsimp only [vBob]
    rw [stepView_bobStart_eq_move_vis_kg hok_s hnext_s hnext_m]
    exact Symbolic.Swarm.CREF.CliPure.vis_bobStart hnext_m hbobOpk4
      (Symbolic.Swarm.CREF.CliPure.rpk_getMessageSentAt_of_at? hek4)
      (Symbolic.Swarm.CREF.CliPure.rpk_getMessageSentAt_of_at? hct4)
      (Symbolic.Swarm.CREF.CliPure.rpk_getMessageSentAt_of_at? hmsg4)
  have hsetup_out : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g_out :=
    ghostAndSemMatchKeygenSetup_transfer hfr hlen_setup4 hex'.2.1
  have hvis'_lt := matchesEventsAtKeygen_visStampsLt hex'.2.2.2.2 hex'.2.2.2.1.2.1
    hex'.2.2.2.1.2.2.1 hlen04 htr0_lt
  have hgwf_pre := ghostWFKeygen_transfer hfr hvis'_lt hex'.2.2.1
  have hgwf_out : DY.Libsignal.Composed.Refinement.Keygen.GhostWFKeygen ks g_out (vis' ++ vBob) := by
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
      exact (stepsWF_append_iff_kg ss' (pre ++ [sBob]) (setupTraceN ks)).mpr
        ⟨hex'.2.2.2.1.2.2.1, hwf_pre⟩
    · rw [List.append_assoc]
      refine stepsStateFaithfulN_append_noLoad_kg hex'.2.2.2.1.2.2.2 ?_
      intro u hu
      simp only [pre, sBob, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hme_pre_out := matchesEventsAtKeygen_transfer hfr hex'.2.2.2.2 hex'.2.2.2.1.2.1
    hex'.2.2.2.1.2.2.1 hlen04
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  have hev_party : ev.party = ks.bob := hbob
  have hev_cmd : ev.cmd = .recv peer := hcmd_eq
  have hev_input : ev.input = c.stdin := by
    simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq]
  have hev_kind : DY.Libsignal.Composed.Refinement.Keygen.inputKindKg ev = .recv := by
    simp [DY.Libsignal.Composed.Refinement.Keygen.inputKindKg, ev, runEventOfKg, hcmd_eq]
  have hev_coins : ev.coins = c.coins := rfl
  have hev_exit : ev.exit = some (0, out) := rfl
  have hx4_g' : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g' tr4 c.stdin :=
    ⟨DY.Bytes.AttackerKnows_le _ _ _ hle04 hek_ak0,
     DY.Bytes.AttackerKnows_le _ _ _ hle04 hct_ak0,
     DY.Bytes.AttackerKnows_le _ _ _ hle04 hmsg_ak0, hmatch0, q, hc.parse_eq, hfaith0⟩
  have hx4_out : x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
      interp ks S g_out tr4 c.stdin :=
    preKeyRepOnKeygen_transfer hga htr4_lt hx4_g'
  have hmatch_out := hx4_out.2.2.2.1
  have hinp_out : BytesMatchEntryKeygen interp kyber1024KeyPair ks S g_out
      (DY.Libsignal.Composed.Refinement.Keygen.inputKindKg ev) ev.input
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList,
        .preKeyRecv, none⟩ := by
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
        have hopk_t : bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) =
            some (randTerm (22 + 10 * oidx) 32) :=
          bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
        have hopk_s : keygenOpkSec? ks.coinsB ks.nB (BitVec.ofNat 32 (oidx + 1)) =
            some (keygenOpkSec ks.coinsB oidx) :=
          keygenOpkSec?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩
        rw [Symbolic.Swarm.CREF.TR.gamma_dhPk,
          gamma_bobOpkTerm?_eq hwf hsetup_out hopk_t hopk_s]
        rfl
  have hcoins_ne : c.coins ≠ [] := by intro hnil; rw [hnil] at hcoins; cases hcoins
  have hdrs_out : DY.Libsignal.Composed.Refinement.Keygen.DrawsMatchKeygen
      interp kyber1024KeyPair ks S g_out
      [⟨.rng, [randTerm tr4.length 32], .single, none⟩] ev.coins := by
    refine ⟨[c.coins], fun p hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hcoins_ne,
      by simp [hev_coins], .cons ⟨rfl, ?_⟩ .nil⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    unfold gamma randTerm
    rw [gamma'_pack_random]
    simp [DY.Libsignal.Composed.Refinement.concretizeRandom, DY.Libsignal.Composed.Refinement.node,
      g_out, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt_self]
  have hm_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g' tr4.length m :=
    Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_symDec hdec
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg
        (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr0_lt hmsg_ak0) hparse).2.2.2.1
  have houts_out : DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen
      interp kyber1024KeyPair ks S g_out ev
      [⟨.accept, [m], .single,
         some (match opkTerm?.map DY.DiffieHellman.dhPk with
           | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append
               (Symbolic.Swarm.CREF.TR.EvE (.OPKUsed ks.bob opkPk))
           | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩]
      (evs₁.foldl stepBundleIdsKg none) := by
    simp only [DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen, hev_exit, hev_cmd]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact (Symbolic.Swarm.CREF.cbadG2_gamma_eq hga hm_lt).trans hm_g
  have hrf_out : DY.Libsignal.Composed.Refinement.Keygen.ReadsFaithfullyKeygen
      interp ks S g_out tr4
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map DY.DiffieHellman.dhPk).toList,
        .preKeyRecv, none⟩ ev.input := by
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
    refine ⟨hnotActive q hc.parse_eq,
      freshKyberPreKeyOnKg_transfer hga hReach4 (Nat.le_refl _) hfresh4_g', ?_, ?_⟩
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
        have hopk_t : bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) =
            some (randTerm (22 + 10 * oidx) 32) :=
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
      hpre_inv ?_ ?_ hnrc'
    · intro u hu tr_u vis_u salts_u inp_u hcol
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact hcol
    · intro vis₁ hcol
      have htr_app : runTraceN ks (ss' ++ pre) = tr4 := by
        unfold runTraceN; rw [runSteps_append]; rfl
      rw [htr_app, hev_input] at hcol
      obtain ⟨p₀, ek₀, ct₀, msg₀, hp₀, _, hct₀, _, hkm₀⟩ := hcol
      cases hc.parse_eq.symm.trans hp₀
      cases (Symbolic.Swarm.CREF.CliPure.rpk_getMessageSentAt_of_at? hct4).symm.trans hct₀
      have hct_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g_out tr4.length
          (⟨ek₀, x.ct, msg₀⟩ : PreKeyRepKg).ct := by
        have htr4_out := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable
          interp S g_out tr4.length hReach4 (Nat.le_refl _)
        exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr4_out
          (Symbolic.Swarm.CREF.CliPure.rpk_getMessageSentAt_of_at? hct4)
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
theorem recv_prekey_n_explained
    {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks)
    (accepted : List HwBytes)
    (stB : PqParty)
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (evs₁ : List CliEventKg) (g : Ghost) (ss : List Step) (vis : List VisEntry)
    (hexp : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs₁)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (c : CliCallKg) (code : Nat) (out : HwBytes)
    (hbob : c.party = ks.bob)
    (hcmd : ∃ peer, c.cmd = .recv peer)
    (hcoins : code = 0 → c.coins.length = 32)
    (hnotActive : ∀ p, DY.Libsignal.PQXDH.Refinement.parsePreKeyWire c.stdin = some p →
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hrecvContract : BobPrekeyRecvContract stB c code out) :
    let ev : RunEvent := runEventOfKg c (some (code, out))
    (∃ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g' ss' vis' (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks
        (realOpaqueSem interp) g' ss' (evs₁ ++ [.run ev])) ∨
    NextEventCollidesKeygen interp kyber1024KeyPair ks kb
      (realOpaqueSem interp) g ss vis evs₁ ev := by
  intro ev
  by_cases hcode : code = 0
  · subst hcode
    obtain ⟨body, q, kpkId, pqskTerm, kseed, ct_wire, opkTerm?, opkSec?,
      hstdin, hc, hfresh_all⟩ :=
      rpkKg_accept_contract hcontracts hmatch hwf hB hstepInv hrecvContract
    have hreps_ne : ∃ x, x ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) g (runTraceN ks ss) c.stdin :=
      rpkKg_reps_nonempty hwf hc
    by_cases hcol : DY.Libsignal.Composed.Refinement.Keygen.PreKeyStartCollidesOrRejectsKg
        interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss evs₁ c.stdin q
    · right
      obtain ⟨peer, hcmd_eq⟩ := hcmd
      have hev_cmd : ev.cmd = .recv peer := hcmd_eq
      have hev_in : ev.input = wirePrekey :: body := by
        simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq, hstdin]
      have hparse_wb : DY.Libsignal.PQXDH.Refinement.parsePreKeyWire (wirePrekey :: body) = some q := by
        rw [← hstdin]; exact hc.parse_eq
      unfold NextEventCollidesKeygen
      rw [hev_cmd, hev_in]
      refine ⟨⟨out, rfl⟩, Or.inr ⟨q, hparse_wb, Or.inr ⟨hnotActive q hc.parse_eq,
        hfresh_all g ss vis hexp hnrc, hstdin ▸ hcol⟩⟩⟩
    · left
      have hnot_all : ¬ ∀ g' ss' vis',
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ →
          ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ →
          ∀ x' ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
            interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin,
            DY.Libsignal.Composed.Refinement.Keygen.BobSessionStartCollidesOrImplicitRejectsOnKeygen
              interp kyber1024KeyPair ks (realOpaqueSem interp) g' (runTraceN ks ss') vis'
              (DY.Libsignal.Composed.Refinement.Keygen.honestSaltsOfKeygen ks ss') q x' :=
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
    exact ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hrej hexp,
      not_readCollisionKeygen_snoc_rejected hrej hnrc⟩

end Symbolic.Proofs.Keygen.RecvPrekeyN
