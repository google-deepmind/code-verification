/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCerts
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealDecomp81
public import BugInjection.Proofs.Spec.Common443.CompExcuse2
public import BugInjection.Proofs.Spec.Common443.WsIdx1Split40OwnSalt
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Specifications.Model.Instance
import DyLeanLemmas.DY.ALaCarte.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.Trace.Basic

/-!
# Real-Primitive & Real-SPQR `BobStartCollision` Foundations for `Cheval26WeakStateIdx1`

Provides:
1. Fast computable inner wire/MAC/index slices for `Witnesses.Cheval26WeakStateIdx1`.
2. Unconditional scoped `KyberMismatchOn` and Call-3 `StepReadsBobStartMismatch` refutations under
   `CliSetupMatchesRealPinned`.
3. `storedSecrets` reduction to `setupSecrets4` without `import all`.
4. DAG-shared zero-NTT `Val` / `ValCovers` combinators (including known-output SPQR wrappers),
   `Comparse` proxy-root builders for Alice (`recv = []`) and Bob (`recv = [cLast]`), and
   `not_memoCollisionOn_of_enum_candHsBool`.
5. Real-SPQR 64-byte coin pins for Call 1 (`cl₁`) and Call 5 (`cl₅`), `SendingEk` output invariance
   plus 64-prefix candidate coverage for Call 2 (`cl₂`), `spqr₂'` pinning for Call 3, and
   `bobKeys` / `symDec` reductions at Split 40 and Split 81.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs

open scoped DY.Libsignal.Composed

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

unseal DY.Bytes

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.PQXDH (HandshakeKeys PQXDHState agree aliceAgreement discontinuity pqxdhIkm
  pqxdhKdf pqxdhLabel serializedIk errToOption)
open DY.Libsignal.TripleRatchet (RecvChain TRSignalMsg TRState chainKeyAt computeMac
  consumeMessageKey createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte
  parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trHonestWireMsg trMsgKeys zeroSalt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BobStartCollision Compat Ghost KyberMismatchOn MemoCollisionOn OpaqueSymbolSemantics
   PreKeyFields PreKeyRep ProtocolSetup VisEntry assumedInjective bobChain bobKeys bobTerms
   concretizeAll concretizeKemEncap concretizeKemSS concretizeSpqrSendMsg concretizeSpqrSendState
   gamma gamma' litOf node ofByteArray opaqueNode
   parsePreKeyWire plaintextTerms preKeyRepresentations preKeySpqrIndex prefixTerms randTerm
   secretBytes setupPublic setupRandomsAt setupSecret setupTrace spqrIdx spqrKeyBytes spqrKeyNode
   storedSecrets variantBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberCt2 compKyberCt2_length
   compKyberE1 compKyberE2 compKyberPk compKyberPk_length compKyberSk compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemPk gamma'_litOf gamma'_literalToBytes gamma'_randTerm_nz gamma'_randTerm_zero
   gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma'_variant_pack gamma_agree_dhPk_real
   gamma_concat gamma_dhPk_real gamma_hmac_real gamma_litOf_eq gamma_randTerm_nz gamma_symEnc_real
   gamma_trunc8 hmacSha256Fast x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvKey_real
   gamma'_spqrRecvState_real gamma'_spqrSendKey_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrRecvFuelOk spqrRecvKeyFast
   spqrRecvStateFast spqrSendFuelOk spqrSendKeyFast spqrSendMsgFast spqrSendStateFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers StepReadsBobStartMismatch
   assumedInjective_concat assumedInjective_lit assumedInjective_litOf assumedInjective_trWireMsg
   assumedInjective_variant candPairSafe_sound listCovers_append listCovers_cons listCovers_mono
   listCovers_nil noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
  (PQXDHStEntry encMac encOut encSalt encSt encWire iniAliceOut iniAliceStartState iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs
  (cliCoins2Fast wire3Idx1Bytes wire6Idx1Bytes x40Idx1 x81Idx1)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40
  (ptAt rngAt send37Fast sendAt sendAt37_eq_fast sendAt37_parses)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobRng41Bytes bobSt81)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wire40Fast wire81Fast wireAt wireAt40_eq_fast wireAt40_parses wireAt81_eq_fast wireAt81_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
  (sendAt80_eq_fast sendAt80_parses wire80Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
  (Split40RealWitness compKyberE1_length compKyberE2_length compKyberRow1_encaps_decaps
   compKyberRow2_encaps_decaps not_kyberMismatchOn_compKyberRow1 not_kyberMismatchOn_compKyberRow2
   not_stepReadsCollisionOn_bobStart_compKyberRow1 setup_pqpk_sk_pins)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81 (Split81RealWitness)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq
   trStateProxyRoots)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Fast Inner Wire, MAC, & SPQR Index Constants -/

@[expose] def innerWire37Fast : HwBytes :=
  match parsePreKeyWire send37Fast with
  | some q => q.message.take (q.message.length - 8)
  | none => []

@[expose] def innerWire40Fast : HwBytes :=
  match parsePreKeyWire wire40Fast with
  | some q => q.message.take (q.message.length - 8)
  | none => []

@[expose] def innerMac40Fast : HwBytes :=
  match parsePreKeyWire wire40Fast with
  | some q => q.message.drop (q.message.length - 8)
  | none => []

@[expose] def spqrIdx40Fast : UInt32 :=
  match parsePreKeyWire wire40Fast with
  | some q => preKeySpqrIndex q
  | none => 0

@[expose] def innerWire80Fast : HwBytes :=
  match parsePreKeyWire wire80Fast with
  | some q => q.message.take (q.message.length - 8)
  | none => []

@[expose] def innerWire81Fast : HwBytes :=
  match parsePreKeyWire wire81Fast with
  | some q => q.message.take (q.message.length - 8)
  | none => []

@[expose] def innerMac81Fast : HwBytes :=
  match parsePreKeyWire wire81Fast with
  | some q => q.message.drop (q.message.length - 8)
  | none => []

@[expose] def spqrIdx81Fast : UInt32 :=
  match parsePreKeyWire wire81Fast with
  | some q => preKeySpqrIndex q
  | none => 0

theorem wire40_preKeyId_none_bool :
    (parsePreKeyWire wire40Fast).map (fun q => q.preKeyId.isNone) = some true := by
  decide +kernel

theorem wire81_preKeyId_none_bool :
    (parsePreKeyWire wire81Fast).map (fun q => q.preKeyId.isNone) = some true := by
  decide +kernel

theorem wireAt40_fields {p : PreKeyFields} (hp : parsePreKeyWire (wireAt 40) = some p) :
    p.preKeyId = none ∧
    preKeySpqrIndex p = spqrIdx40Fast ∧
    p.message.take (p.message.length - 8) = innerWire40Fast ∧
    p.message.drop (p.message.length - 8) = innerMac40Fast := by
  have hp' : parsePreKeyWire wire40Fast = some p := by rwa [← wireAt40_eq_fast]
  have hn := wire40_preKeyId_none_bool
  rw [hp', Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none] at hn
  refine ⟨hn, ?_, ?_, ?_⟩ <;> simp [spqrIdx40Fast, innerWire40Fast, innerMac40Fast, hp']

theorem wireAt81_fields {p : PreKeyFields} (hp : parsePreKeyWire (wireAt 81) = some p) :
    p.preKeyId = none ∧
    preKeySpqrIndex p = spqrIdx81Fast ∧
    p.message.take (p.message.length - 8) = innerWire81Fast ∧
    p.message.drop (p.message.length - 8) = innerMac81Fast := by
  have hp' : parsePreKeyWire wire81Fast = some p := by rwa [← wireAt81_eq_fast]
  have hn := wire81_preKeyId_none_bool
  rw [hp', Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none] at hn
  refine ⟨hn, ?_, ?_, ?_⟩ <;> simp [spqrIdx81Fast, innerWire81Fast, innerMac81Fast, hp']

theorem spqrIdx40Fast_eq : spqrIdx40Fast = 2 := by decide +kernel
theorem spqrIdx81Fast_eq : spqrIdx81Fast = 1 := by decide +kernel
theorem innerWire37Fast_eq_cert : innerWire37Fast = innerWire37Cert := by decide +kernel
theorem innerWire81Fast_eq_cert : innerWire81Fast = innerWire37Cert := by decide +kernel
theorem innerWire40Fast_eq_cert : innerWire40Fast = innerWire40Cert := by decide +kernel
theorem innerWire80Fast_eq_cert : innerWire80Fast = innerWire80Cert := by decide +kernel

/-! ## 2. Unconditional Scoped `KyberMismatchOn` & `StepReadsBobStartMismatch` Refutations -/

theorem not_kyberMismatchOn_x40_real {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₁ tr₂ tr₃ : ExecTrace} {cl₁ cl₂ : Nat}
    {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g)
    (hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1) :
    ¬ KyberMismatchOn i r S g p (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂) := by
  obtain ⟨hpk, _, hsk⟩ := setup_pqpk_sk_pins hfit hc
  exact not_kyberMismatchOn_compKyberRow1 hfit.1.2.2 rfl hpk hsk hent₁

theorem not_kyberMismatchOn_x81_real {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₁ tr₂ tr₄ : ExecTrace} {cl₁ : Nat}
    {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g)
    (hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2) :
    ¬ KyberMismatchOn i r S g p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) := by
  obtain ⟨hpk, _, hsk⟩ := setup_pqpk_sk_pins hfit hc
  exact not_kyberMismatchOn_compKyberRow2 hfit.1.2.2 rfl hpk hsk hent₂

theorem not_stepReadsBobStartMismatch_of_pin {i : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr₁ tr_bob : ExecTrace}
    {input : HwBytes} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g)
    (hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1)
    (hget_ct : tr_bob.getMessageSentAt mh.ct =
      some (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4)
        (setupPublic r 6) none).ct) :
    ¬ StepReadsBobStartMismatch i r S g tr_bob input mh := by
  obtain ⟨hpk, _, hsk⟩ := setup_pqpk_sk_pins hfit hc
  refine not_stepReadsCollisionOn_bobStart_compKyberRow1 hfit.1.2.2 ?_ hpk hsk hent₁
  intro ct hget _
  rw [hget_ct] at hget
  injection hget with hct
  exact hct.symm

theorem not_stepReadsBobStartMismatch_of_pin_row2 {i : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr₄ tr_bob : ExecTrace}
    {input : HwBytes} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g)
    (hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2)
    (hget_ct : tr_bob.getMessageSentAt mh.ct =
      some (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4)
        (setupPublic r 6) none).ct) :
    ¬ StepReadsBobStartMismatch i r S g tr_bob input mh := by
  obtain ⟨hpk, _, hsk⟩ := setup_pqpk_sk_pins hfit hc
  rintro ⟨p, ek, ct, msg, _, _, hget, _, hkm⟩
  rcases hkm with ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩
  rw [hget_ct] at hget
  injection hget with hct0
  exact not_kyberMismatchOn_compKyberRow2 hfit.1.2.2 hct0.symm hpk hsk hent₂
    ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩

/-! ## 3. Setup Secret/Public Pins & `storedSecrets` Reduction -/

theorem setup_secret_gamma_pins {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g) :
    r.alice = "alice" ∧ r.bob = "bob" ∧ r.withOpk = false ∧ r.alice ≠ r.bob ∧
    gamma i S g (randTerm 0 32) = aliceIdFast ∧
    gamma i S g (randTerm 5 32) = bobIdFast ∧
    gamma i S g (randTerm 10 32) = spkFast ∧
    gamma i S g (randTerm 16 64) = pqskFast ∧
    gamma i S g (setupPublic r 6) = compKyberPk := by
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have halice : r.alice = "alice" := hfit.2.2.1
  have hbob : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = false := hfit.1.1.2.1
  obtain ⟨_, hpk6, _⟩ := setup_pqpk_sk_pins hfit hc
  have hR := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe
  have hs0 : secretBytes r 0 = aliceIdFast := hfit.1.1.2.2.2.2.2.2.1.trans aliceId_eq_fast
  have hs1 : secretBytes r 1 = bobIdFast := hfit.1.1.2.2.2.2.2.2.2.1.trans bobId_eq_fast
  have hs2 : secretBytes r 2 = spkFast := hfit.1.1.2.2.2.2.2.2.2.2.1.trans spk_eq_fast
  have hs4 : secretBytes r 4 = pqskFast := hfit.2.1.2.1
  have hγ : ∀ (idx ts sz : Nat), sz ≠ 0 → (ts, sz) ∈ setupRandomsAt r →
      (setupRandomsAt r)[idx]? = some (ts, sz) →
      gamma i S g (randTerm ts sz) = secretBytes r idx := by
    intro idx ts sz hsz hmem hget
    rw [gamma_randTerm_nz i S g hsz, hc.1 (ts, sz) hmem]
    unfold secretBytes
    rw [hget]
    rfl
  have hm0 : (0, 32) ∈ setupRandomsAt r := by rw [hR]; simp
  have hm1 : (5, 32) ∈ setupRandomsAt r := by rw [hR]; simp
  have hm2 : (10, 32) ∈ setupRandomsAt r := by rw [hR]; simp
  have hm4 : (16, 64) ∈ setupRandomsAt r := by rw [hR]; simp
  have hg0 : (setupRandomsAt r)[0]? = some (0, 32) := by rw [hR, hopk]; rfl
  have hg1 : (setupRandomsAt r)[1]? = some (5, 32) := by rw [hR, hopk]; rfl
  have hg2 : (setupRandomsAt r)[2]? = some (10, 32) := by rw [hR, hopk]; rfl
  have hg4 : (setupRandomsAt r)[4]? = some (16, 64) := by rw [hR, hopk]; rfl
  exact ⟨halice, hbob, hopk, hNe,
    (hγ 0 0 32 (by decide) hm0 hg0).trans hs0,
    (hγ 1 5 32 (by decide) hm1 hg1).trans hs1,
    (hγ 2 10 32 (by decide) hm2 hg2).trans hs2,
    (hγ 4 16 64 (by decide) hm4 hg4).trans hs4,
    hpk6⟩

@[expose] def setupSecrets4 : List DY.Bytes :=
  [DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := randTerm 0 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := randTerm 5 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := randTerm 10 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState)]

theorem storedSecrets_sub_setupSecrets4 {r : ProtocolSetup}
    {ms : List DY.Libsignal.Composed.Refinement.Move}
    (hNe : r.alice ≠ r.bob) (halice : r.alice = "alice") (hbob : r.bob = "bob")
    (hopk : r.withOpk = false)
    (hns : ∀ m ∈ ms, m.isSetup = false)
    (hreach : (DY.Libsignal.Composed.Refinement.runTraceMoves r ms).Reachable
      DY.Libsignal.Composed.reachability) :
    ∀ u ∈ storedSecrets (DY.Libsignal.Composed.Refinement.runTraceMoves r ms),
      u ∈ setupSecrets4 := by
  have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable
    (DY.Libsignal.Composed.Refinement.runTraceMoves r ms) hreach
  intro u hu
  obtain ⟨j, _, ⟨part, ⟨kind, sk⟩⟩, hat, rfl⟩ := CompRX0NBSC38Parts.mem_storedSecrets_iff.mp hu
  have hkind := hinv.stOK part ⟨kind, sk⟩ j hat
  dsimp only [Symbolic.Swarm.COMPOSED.CompInv.KindOK] at hkind
  cases kind with
  | identity =>
    rcases CompSetupSecrecy.ikAt_cases_of_no_setup hNe hns hkind with ⟨hp, rfl, _⟩ | ⟨hp, rfl, _⟩
    · rw [hp, halice, CompSetupSecrecy.setupSecret_0 hNe]; simp [setupSecrets4]
    · rw [hp, hbob, CompSetupSecrecy.setupSecret_1 hNe]; simp [setupSecrets4]
  | signedPrekey =>
    obtain ⟨hp, rfl, _⟩ := CompSetupSecrecy.spkAt_eq_of_no_setup hNe hns hkind
    rw [hp, hbob, CompSetupSecrecy.setupSecret_2 hNe]; simp [setupSecrets4]
  | pqPrekey =>
    obtain ⟨hp, rfl, _⟩ := CompSetupSecrecy.pqAt_eq_of_no_setup hNe hns hkind
    rw [hp, hbob, CompSetupSecrecy.setupSecret_4 hNe]; simp [setupSecrets4]
  | oneTimePrekey =>
    obtain ⟨t, rfl, _, hev⟩ := hkind
    rcases CompSetupSecrecy.setupTrace_eventLoggedAt_cases hNe
        (CompSetupSecrecy.noNewNonMovePQEv_runTrace r ms hns _ (t + 1) rfl hev) with
      ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hopk_true, _, _⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · exact False.elim (Bool.noConfusion (hopk.symm.trans hopk_true))

/-! ## 4. `not_memoCollisionOn_of_enum_candHsBool` & `Val` Combinators -/

theorem not_memoCollisionOn_of_enum_candHsBool {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {baseTerms newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    (henum : ∀ u ∈ prefixTerms r tr vis,
      u ∈ baseTerms ∨ ∃ ls ∈ sts, u = DY.Comparse.serialize ls)
    (hNew : ListCovers (plaintextTerms vis ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp S g t).memo))
    (hProxy : ListCovers (plaintextTerms vis ++ newPts) shapeFn proxyCs
      ((baseTerms ++ sts.flatMap trStateProxyRoots).flatMap
        fun t => (gamma' interp S g t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := hb
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  obtain ⟨c₁, hc₁_mem, hc₁_cov⟩ := hNew x₁ hx₁
  have hcheckPair : ∀ {c₂ : CandEntry}, c₂ ∈ proxyCs ++ newCs →
      EntryCovered (plaintextTerms vis ++ newPts) shapeFn c₂ x₂ → False := by
    intro c₂ hc₂_mem hc₂_cov
    by_cases hb_eq : c₁.bytes = c₂.bytes
    · have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
      have hbuck : c₂ ∈ trieBucket
          ((proxyCs ++ newCs).foldl
            (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
          (firstTwoBytesKey c₁.bytes) := by
        rw [hkey]
        exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
          (Or.inl hc₂_mem)
      have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck
      exact candPairSafe_sound hc₁_cov hc₂_cov hsafe ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
    · exact hb_eq (hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm))
  rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
    rcases henum t₂ ht₂ with hbase | ⟨ls, hls, rfl⟩
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, List.mem_append_left _ hbase, hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · rcases serialize_localTR_memo interp S g ls hmx₂ with ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
      · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
          (List.mem_flatMap.mpr ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ls, hls, hp⟩), hmxp⟩)
        exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
      · have hinj₁ : assumedInjective x₁.1 = true := by
          rcases hinj with h1 | h2
          · exact h1
          · rw [hinj₂] at h2; cases h2
        have hc₁_ai := hc₁_cov.2.1 hinj₁
        have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_ai, Bool.not_true, Bool.false_or] at hanc₁
        have hsfx_mem := hAnchors ls hls
        have hno_sfx := List.all_eq_true.mp hanc₁ _ hsfx_mem
        rw [← hbytes, ← hc₁_cov.1] at hsfx₂
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsfx₂
        rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop
  · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hNew x₂ hx₂_new
    exact hcheckPair (List.mem_append_right _ hc₂_mem) hc₂_cov

/-! ### DAG-Shared Zero-NTT `Val` / `ValCovers` Combinators -/

abbrev Val : Type := HwBytes × List CandEntry

@[expose] def ValCovers (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (v : Val) (t : DY.Bytes) : Prop :=
  gamma interp S g t = v.1 ∧ ListCovers pts shapeFn v.2 (gamma' interp S g t).memo

@[expose] def candEq (a b : CandEntry) : Bool :=
  Nat.beq a.shapeTag b.shapeTag &&
  Bool.beq a.ai b.ai &&
  Bool.beq a.isPt b.isPt &&
  (a.bytes == b.bytes)

private theorem candEq_eq_true {a b : CandEntry} (h : candEq a b = true) : a = b := by
  rcases a with ⟨t1, ai1, pt1, bs1⟩
  rcases b with ⟨t2, ai2, pt2, bs2⟩
  unfold candEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, hai⟩, hpt⟩, rfl⟩
  cases ai1 <;> cases ai2 <;> try cases hai
  all_goals (cases pt1 <;> cases pt2 <;> try cases hpt)
  all_goals rfl

@[expose] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) n (k 0) (fun m => k (Nat.add m 1))

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

@[expose] def forceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  @Bool.casesOn (fun _ => α) b (k false) (k true)

theorem forceBool_eq {α : Type} (b : Bool) (k : Bool → α) : forceBool b k = k b := by
  cases b <;> rfl

@[expose] def dedupCandsAcc : List CandEntry → List CandEntry → List CandEntry
  | [], acc => acc
  | c :: cs, acc =>
    if acc.any (candEq · c) then
      dedupCandsAcc cs acc
    else
      forceNat c.shapeTag fun tag =>
      forceBool c.ai fun ai =>
      forceBool c.isPt fun isPt =>
      forceListBV8 c.bytes fun bs =>
        dedupCandsAcc cs ({ shapeTag := tag, ai := ai, isPt := isPt, bytes := bs } :: acc)

@[expose] def dedupCands (cs : List CandEntry) : List CandEntry :=
  dedupCandsAcc cs []

@[expose] def withDedupCands {α : Type} :
    List CandEntry → List CandEntry → (List CandEntry → α) → α
  | [], acc, k => k acc
  | c :: cs, acc, k =>
    if acc.any (candEq · c) then
      withDedupCands cs acc k
    else
      forceNat c.shapeTag fun tag =>
      forceBool c.ai fun ai =>
      forceBool c.isPt fun isPt =>
      forceListBV8 c.bytes fun bs =>
        withDedupCands cs ({ shapeTag := tag, ai := ai, isPt := isPt, bytes := bs } :: acc) k

theorem withDedupCands_eq {α : Type} (k : List CandEntry → α) :
    ∀ (cs acc : List CandEntry), withDedupCands cs acc k = k (dedupCandsAcc cs acc)
  | [], _ => rfl
  | c :: cs, acc => by
    unfold withDedupCands dedupCandsAcc
    split_ifs
    · exact withDedupCands_eq k cs acc
    · simp only [forceNat_eq, forceBool_eq, forceListBV8_eq]
      exact withDedupCands_eq k cs _

private theorem mem_dedupCandsAcc {x : CandEntry} :
    ∀ (cs acc : List CandEntry), (x ∈ acc ∨ x ∈ cs) → x ∈ dedupCandsAcc cs acc
  | [], acc, h => h.elim id (fun h => nomatch h)
  | c :: cs, acc, h => by
    dsimp only [dedupCandsAcc]
    simp only [forceNat_eq, forceBool_eq, forceListBV8_eq]
    have hc_eta : ({ shapeTag := c.shapeTag, ai := c.ai, isPt := c.isPt, bytes := c.bytes } :
        CandEntry) = c := by
      cases c; rfl
    rw [hc_eta]
    split_ifs with hany
    · apply mem_dedupCandsAcc cs acc
      rcases h with hacc | hcs
      · exact Or.inl hacc
      · rcases List.mem_cons.mp hcs with rfl | hrest
        · obtain ⟨y, hy_mem, heq⟩ := List.any_eq_true.mp hany
          exact Or.inl ((candEq_eq_true heq) ▸ hy_mem)
        · exact Or.inr hrest
    · apply mem_dedupCandsAcc cs (c :: acc)
      rcases h with hacc | hcs
      · exact Or.inl (List.mem_cons_of_mem _ hacc)
      · rcases List.mem_cons.mp hcs with rfl | hrest
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hrest

theorem mem_dedupCands {x : CandEntry} {cs : List CandEntry} (h : x ∈ cs) :
    x ∈ dedupCands cs :=
  mem_dedupCandsAcc cs [] (Or.inr h)

private theorem mem_dedupCandsAcc_sub {x : CandEntry} :
    ∀ (cs acc : List CandEntry), x ∈ dedupCandsAcc cs acc → x ∈ acc ∨ x ∈ cs
  | [], acc, h => Or.inl h
  | c :: cs, acc, h => by
    dsimp only [dedupCandsAcc] at h
    simp only [forceNat_eq, forceBool_eq, forceListBV8_eq] at h
    have hc_eta : ({ shapeTag := c.shapeTag, ai := c.ai, isPt := c.isPt, bytes := c.bytes } :
        CandEntry) = c := by
      cases c; rfl
    rw [hc_eta] at h
    split_ifs at h
    · rcases mem_dedupCandsAcc_sub cs acc h with hacc | hcs
      · exact Or.inl hacc
      · exact Or.inr (List.mem_cons_of_mem _ hcs)
    · rcases mem_dedupCandsAcc_sub cs (c :: acc) h with hacc | hcs
      · rcases List.mem_cons.mp hacc with rfl | hacc'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc'
      · exact Or.inr (List.mem_cons_of_mem _ hcs)

theorem mem_dedupCands_sub {x : CandEntry} {cs : List CandEntry} (h : x ∈ dedupCands cs) :
    x ∈ cs :=
  (mem_dedupCandsAcc_sub cs [] h).elim (fun h => nomatch h) id

@[expose] def vDedup (v : Val) : Val := (forceListBV8 v.1 id, dedupCands v.2)

@[expose] def withVal {α : Type} (v : Val) (k : Val → α) : α :=
  forceListBV8 v.1 fun bs =>
  withDedupCands v.2 [] fun cs =>
    k (bs, cs)

theorem withVal_eq {α : Type} (v : Val) (k : Val → α) : withVal v k = k (vDedup v) := by
  unfold withVal vDedup dedupCands
  rw [forceListBV8_eq, forceListBV8_eq, id_eq, withDedupCands_eq]

theorem step_withVal {α : Type} {raw v : Val} (h : vDedup raw = v) (k : Val → α) :
    withVal raw k = k v := by
  rw [withVal_eq, h]

theorem valCovers_dedup {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {v : Val} {t : DY.Bytes}
    (h : ValCovers interp S g pts shapeFn v t) :
    ValCovers interp S g pts shapeFn (vDedup v) t := by
  refine ⟨by dsimp only [vDedup]; rw [forceListBV8_eq, id_eq]; exact h.1, ?_⟩
  exact listCovers_mono (fun _ hx => mem_dedupCands hx) h.2

theorem valCovers_list {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {vs : List Val} {ts : List DY.Bytes}
    (h : List.Forall₂ (ValCovers interp S g pts shapeFn) vs ts) :
    ListCovers pts shapeFn (dedupCands (vs.flatMap Prod.snd))
      (ts.flatMap fun t => (gamma' interp S g t).memo) := by
  refine listCovers_mono (fun _ hx => mem_dedupCands hx) ?_
  induction h with
  | nil => exact listCovers_nil _ _ _
  | cons hv _ ih =>
    simp only [List.flatMap_cons]
    exact listCovers_append hv.2 ih

@[expose] def vRand (tag : Nat) (isPt : Bool) (bs : HwBytes) : Val :=
  (bs, [{ shapeTag := tag, ai := true, isPt := isPt, bytes := bs }])

@[expose] def vLit (bs : HwBytes) : Val :=
  (bs, [{ shapeTag := 0, ai := false, isPt := false, bytes := bs }])

@[expose] def vConcat (a b : Val) : Val :=
  let bs := a.1 ++ b.1
  (bs, { shapeTag := 0, ai := false, isPt := false, bytes := bs } :: (a.2 ++ b.2))

@[expose] def vDhPk (tag : Nat) (sk : Val) : Val :=
  let bs := x25519PubBytesFast sk.1
  (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: sk.2)

@[expose] def vAgreeDhPk (tag pkTag1 pkTag2 : Nat) (sk1 sk2 : Val) : Val :=
  let pk1 := x25519PubBytesFast sk1.1
  let pk2 := x25519PubBytesFast sk2.1
  let bs := x25519DhBytesFast sk1.1 pk2
  (bs,
    { shapeTag := tag, ai := true, isPt := false, bytes := bs } ::
    { shapeTag := pkTag1, ai := true, isPt := false, bytes := pk1 } ::
    { shapeTag := pkTag2, ai := true, isPt := false, bytes := pk2 } ::
    (sk1.2 ++ sk2.2))

@[expose] def vDhPkKnown (tag : Nat) (sk : Val) (pkBs : HwBytes) : Val :=
  (pkBs, { shapeTag := tag, ai := true, isPt := false, bytes := pkBs } :: sk.2)

@[expose] def vAgreeDhPkKnown (tag pkTag1 pkTag2 : Nat) (sk1 sk2 : Val)
    (pk1Bs pk2Bs dhBs : HwBytes) : Val :=
  (dhBs,
    { shapeTag := tag, ai := true, isPt := false, bytes := dhBs } ::
    { shapeTag := pkTag1, ai := true, isPt := false, bytes := pk1Bs } ::
    { shapeTag := pkTag2, ai := true, isPt := false, bytes := pk2Bs } ::
    (sk1.2 ++ sk2.2))

@[expose] def forceBV32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  forceNat x.toNat fun n => k (BitVec.ofNat 32 n)

private theorem forceBV32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    forceBV32 x k = k x := by
  unfold forceBV32
  rw [forceNat_eq]
  have hx : BitVec.ofNat 32 x.toNat = x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  rw [hx]

@[expose] def forceShaState {α : Type} (st : ByteSpecs.ShaState)
    (k : ByteSpecs.ShaState → α) : α :=
  match st.1 with
  | [w0, w1, w2, w3, w4, w5, w6, w7] =>
    forceBV32 w0 fun w0' =>
    forceBV32 w1 fun w1' =>
    forceBV32 w2 fun w2' =>
    forceBV32 w3 fun w3' =>
    forceBV32 w4 fun w4' =>
    forceBV32 w5 fun w5' =>
    forceBV32 w6 fun w6' =>
    forceBV32 w7 fun w7' =>
      k ⟨[w0', w1', w2', w3', w4', w5', w6', w7'], rfl⟩
  | _ => k st

private theorem forceShaState_eq {α : Type} (st : ByteSpecs.ShaState)
    (k : ByteSpecs.ShaState → α) : forceShaState st k = k st := by
  rcases st with ⟨l, hl⟩
  unfold forceShaState
  dsimp only
  split
  · simp only [forceBV32_eq]
  · rfl

@[expose] def foldBlocksForced (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState) :
    ByteSpecs.ShaState → List HwBytes → ByteSpecs.ShaState
  | st, [] => st
  | st, blk :: blks =>
    forceListBV8 blk fun blk' =>
    forceShaState (F st blk') fun st' =>
      foldBlocksForced F st' blks

private theorem foldBlocksForced_eq (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState) :
    ∀ (st : ByteSpecs.ShaState) (blks : List HwBytes),
      foldBlocksForced F st blks = blks.foldl F st
  | st, [] => rfl
  | st, blk :: blks => by
    unfold foldBlocksForced
    rw [forceListBV8_eq, forceShaState_eq]
    exact foldBlocksForced_eq F (F st blk) blks

@[expose] def sha256Forced (m : HwBytes) : HwBytes :=
  forceListBV8 m fun m' =>
  forceListBV8 (ByteSpecs.sha256Pad m') fun padded =>
  forceShaState (foldBlocksForced sha256CompressFast ByteSpecs.sha256IV (ByteSpecs.chunks64 padded))
    fun finalSt =>
      forceListBV8 (finalSt.toList.flatMap (ByteSpecs.toBEBytes 4)) id

theorem sha256Forced_eq (m : HwBytes) :
    sha256Forced m = ByteSpecs.sha256With sha256CompressFast m := by
  unfold sha256Forced ByteSpecs.sha256With
  simp only [forceListBV8_eq, forceShaState_eq, foldBlocksForced_eq, id_eq]

@[expose] def hmacSha256Forced (key msg : HwBytes) : HwBytes :=
  forceListBV8 key fun k =>
  forceListBV8 msg fun m =>
  forceListBV8 (if 64 < k.length then sha256Forced k else k) fun k' =>
  forceListBV8 (k' ++ List.replicate (64 - k'.length) 0) fun k0 =>
  forceListBV8 (k0.map (· ^^^ 54) ++ m) fun innerIn =>
  forceListBV8 (sha256Forced innerIn) fun inner =>
  forceListBV8 (k0.map (· ^^^ 92) ++ inner) fun outerIn =>
    sha256Forced outerIn

theorem hmacSha256Forced_eq (key msg : HwBytes) :
    hmacSha256Forced key msg = hmacSha256Fast key msg := by
  unfold hmacSha256Forced hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, sha256Forced_eq, id_eq]

@[expose] def vKdf (tag : Nat) (salt ikm : Val) : Val :=
  let bs := hmacSha256Forced salt.1 ikm.1
  (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: (salt.2 ++ ikm.2))

@[expose] def vSymEnc (tag : Nat) (k iv m : Val) : Val :=
  let bs := aesCbcEncryptFast k.1 iv.1 m.1
  (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: (k.2 ++ iv.2 ++ m.2))

@[expose] def vKdfKnown (tag : Nat) (salt ikm : Val) (outBs : HwBytes) : Val :=
  (outBs, { shapeTag := tag, ai := true, isPt := false, bytes := outBs } :: (salt.2 ++ ikm.2))

@[expose] def vSymEncKnown (tag : Nat) (k iv m : Val) (outBs : HwBytes) : Val :=
  (outBs, { shapeTag := tag, ai := true, isPt := false, bytes := outBs } :: (k.2 ++ iv.2 ++ m.2))

@[expose] def vTrunc8 (tag : Nat) (a : Val) : Val :=
  let bs := a.1.take 8
  (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: a.2)

@[expose] def vVariant0 (k : Val) (ver : Fin 4) : Val :=
  let bs := variantBytes k.1 ver
  (bs, { shapeTag := 0, ai := false, isPt := false, bytes := bs } :: k.2)

@[expose] def vTrWireKnown (rk ct pq : Val) (wireBytes : HwBytes) : Val :=
  (wireBytes, { shapeTag := 0, ai := false, isPt := false, bytes := wireBytes } ::
    (rk.2 ++ ct.2 ++ pq.2))

@[expose] def vKemPk (sk : Val) (pkBytes : HwBytes) : Val := (pkBytes, sk.2)

@[expose] def vKemEncapFstKnown (tag : Nat) (pk e : Val) (ctBytes : HwBytes) : Val :=
  (ctBytes, { shapeTag := tag, ai := true, isPt := false, bytes := ctBytes } :: (pk.2 ++ e.2))

@[expose] def vKemEncapSndKnown (tag : Nat) (pk e : Val) (ssBytes : HwBytes) : Val :=
  (ssBytes, { shapeTag := tag, ai := true, isPt := false, bytes := ssBytes } :: (pk.2 ++ e.2))

@[expose] def vSpqrInitKnown (a p : Val) (outBs : HwBytes) : Val := (outBs, a.2 ++ p.2)

@[expose] def vSpqrChainKeyKnown (a p i : Val) (rawKeyBs : HwBytes) : Val :=
  (spqrKeyBytes rawKeyBs, a.2 ++ p.2 ++ i.2)

@[expose] def vSpqrSendStateKnown (st c : Val) (outBs : HwBytes) : Val := (outBs, st.2 ++ c.2)

@[expose] def vSpqrSendKeyKnown (st c : Val) (rawKeyBs : HwBytes) : Val :=
  (spqrKeyBytes rawKeyBs, st.2 ++ c.2)

@[expose] def vSpqrSendMsgKnown (st c : Val) (outBs : HwBytes) : Val := (outBs, st.2 ++ c.2)

@[expose] def vSpqrRecvStateKnown (st m : Val) (outBs : HwBytes) : Val := (outBs, st.2 ++ m.2)

theorem covers_vRand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0) (hγ : gamma interp S g (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → randTerm ts sz = shapeFn tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts) :
    ValCovers interp S g pts shapeFn (vRand tag isPt bs) (randTerm ts sz) := by
  refine ⟨hγ, ?_⟩
  rw [gamma'_randTerm_nz interp S g hsz]
  simp only [node, List.flatMap_nil]
  have hγ' : g.σ ts sz = bs := by rw [← gamma_randTerm_nz interp S g hsz, hγ]
  exact listCovers_cons ⟨hγ'.symm, fun _ => rfl, hsh, hpt⟩ (listCovers_nil _ _ _)

theorem covers_vLitBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {b : ByteArray} {bs : HwBytes}
    (hob : ofByteArray b = bs) :
    ValCovers interp S g pts shapeFn (vLit bs) (DY.Literal.literalToBytes b) := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, ?_⟩
  rw [gamma'_literalToBytes]
  simp only [node, List.flatMap_nil]
  refine listCovers_cons ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)
  rw [assumedInjective_lit]; intro h; cases h

theorem covers_vLitOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} (bs : HwBytes) :
    ValCovers interp S g pts shapeFn (vLit bs) (litOf bs) := by
  refine ⟨gamma_litOf_eq interp S g bs, ?_⟩
  rw [gamma'_litOf]
  simp only [node, List.flatMap_nil]
  refine listCovers_cons ⟨rfl, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)
  rw [assumedInjective_litOf]; intro h; cases h

theorem covers_vConcat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {a b : Val} {ta tb : DY.Bytes}
    (ha : ValCovers interp S g pts shapeFn a ta) (hb : ValCovers interp S g pts shapeFn b tb) :
    ValCovers interp S g pts shapeFn (vConcat a b) (DY.Concat.concat ta tb) := by
  refine ⟨by rw [gamma_concat, ha.1, hb.1]; rfl, ?_⟩
  rw [gamma'_concat]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_cons ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_append ha.2 hb.2)
  · change a.1 ++ b.1 = gamma interp S g ta ++ gamma interp S g tb; rw [ha.1, hb.1]
  · rw [assumedInjective_concat]; intro h; cases h

theorem covers_vDhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {sk : Val} {tsk : DY.Bytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = shapeFn tag)
    (hsk : ValCovers interp S g pts shapeFn sk tsk) (hlen : sk.1.length = 32) :
    ValCovers interp S g pts shapeFn (vDhPk tag sk) (DY.DiffieHellman.dhPk tsk) := by
  have hsk32 : (gamma interp S g tsk).length = 32 := by rw [hsk.1]; exact hlen
  have hpk := gamma'_dhPk_real S g hReal hsk32
  refine ⟨by rw [gamma_dhPk_real S g hReal hsk32, hsk.1]; rfl, ?_⟩
  rw [hpk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨by change x25519PubBytesFast sk.1 = x25519PubBytesFast (gamma interp S g tsk); rw [hsk.1],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hpk] at this; exact this,
     fun h => Bool.noConfusion h⟩ hsk.2

theorem covers_vAgreeDhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {tag pkTag1 pkTag2 : Nat} {sk1 sk2 : Val} {tsk1 tsk2 : DY.Bytes}
    (hsh : tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tsk2) tsk1)).shape = shapeFn tag)
    (hpk1_sh : pkTag1 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk1)).shape = shapeFn pkTag1)
    (hpk2_sh : pkTag2 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk2)).shape = shapeFn pkTag2)
    (hsk1_cov : ValCovers interp S g pts shapeFn sk1 tsk1)
    (hsk2_cov : ValCovers interp S g pts shapeFn sk2 tsk2)
    (hlen1 : sk1.1.length = 32) (hlen2 : sk2.1.length = 32) :
    ValCovers interp S g pts shapeFn (vAgreeDhPk tag pkTag1 pkTag2 sk1 sk2)
      (agree (DY.DiffieHellman.dhPk tsk2) tsk1) := by
  have hsk1 : (gamma interp S g tsk1).length = 32 := by rw [hsk1_cov.1]; exact hlen1
  have hsk2 : (gamma interp S g tsk2).length = 32 := by rw [hsk2_cov.1]; exact hlen2
  have hγ_ag := gamma_agree_dhPk_real S g hc hReal hsk1 hsk2
  rw [hsk1_cov.1, hsk2_cov.1] at hγ_ag
  refine ⟨hγ_ag, ?_⟩
  set u := agree (DY.DiffieHellman.dhPk tsk2) tsk1
  have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk tsk2) =
      DY.DiffieHellman.dhPk tsk2 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq tsk2
  have hu_eq : u =
      if tsk1 ≤ tsk2 then
        ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]; unfold DY.X25519.agree; rw [hnorm]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (DY.DiffieHellman.dhPk tsk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨tsk2⟩ :=
      DY.BytesView.view_pack _
    rw [hview]; rfl
  have hpk1_g := gamma'_dhPk_real S g hReal hsk1
  have hpk2_g := gamma'_dhPk_real S g hReal hsk2
  have hpk1_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk1, x25519PubBytesFast_length]
  have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk2, x25519PubBytesFast_length]
  let cRoot : CandEntry :=
    { shapeTag := tag, ai := true, isPt := false,
      bytes := x25519DhBytesFast sk1.1 (x25519PubBytesFast sk2.1) }
  let cPk1 : CandEntry :=
    { shapeTag := pkTag1, ai := true, isPt := false, bytes := x25519PubBytesFast sk1.1 }
  let cPk2 : CandEntry :=
    { shapeTag := pkTag2, ai := true, isPt := false, bytes := x25519PubBytesFast sk2.1 }
  intro x hx
  by_cases hord : tsk1 ≤ tsk2
  · have hu1 : u = ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S g hReal hpk2_len hsk1
    rw [← hu1] at hdh
    have hbytes_u : (gamma' interp S g u).bytes = cRoot.bytes := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk2 | hx_sk1
    · refine ⟨cRoot, List.mem_cons_self, ⟨hbytes_u.symm, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
      intro hnz; have := hsh hnz; rw [hdh] at this; exact this
    · rw [hpk2_g] at hx_pk2
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx_pk2
      rcases hx_pk2 with rfl | hx_sk2
      · refine ⟨cPk2, by simp [vAgreeDhPk, cPk2], ⟨?_, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
        · change x25519PubBytesFast sk2.1 = x25519PubBytesFast (gamma interp S g tsk2)
          rw [hsk2_cov.1]
        · intro hnz; have := hpk2_sh hnz; rw [hpk2_g] at this; exact this
      · obtain ⟨c, hc_mem, hcov⟩ := hsk2_cov.2 x hx_sk2
        exact ⟨c, by simp [vAgreeDhPk, hc_mem], hcov⟩
    · obtain ⟨c, hc_mem, hcov⟩ := hsk1_cov.2 x hx_sk1
      exact ⟨c, by simp [vAgreeDhPk, hc_mem], hcov⟩
  · have hu2 : u = ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S g hReal hpk1_len hsk2
    rw [← hu2] at hdh
    have hbytes_u : (gamma' interp S g u).bytes = cRoot.bytes := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk1 | hx_sk2
    · refine ⟨cRoot, List.mem_cons_self, ⟨hbytes_u.symm, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
      intro hnz; have := hsh hnz; rw [hdh] at this; exact this
    · rw [hpk1_g] at hx_pk1
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx_pk1
      rcases hx_pk1 with rfl | hx_sk1
      · refine ⟨cPk1, by simp [vAgreeDhPk, cPk1], ⟨?_, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
        · change x25519PubBytesFast sk1.1 = x25519PubBytesFast (gamma interp S g tsk1)
          rw [hsk1_cov.1]
        · intro hnz; have := hpk1_sh hnz; rw [hpk1_g] at this; exact this
      · obtain ⟨c, hc_mem, hcov⟩ := hsk1_cov.2 x hx_sk1
        exact ⟨c, by simp [vAgreeDhPk, hc_mem], hcov⟩
    · obtain ⟨c, hc_mem, hcov⟩ := hsk2_cov.2 x hx_sk2
      exact ⟨c, by simp [vAgreeDhPk, hc_mem], hcov⟩

theorem covers_vDhPkKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {sk : Val} {tsk : DY.Bytes} {pkBs : HwBytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = shapeFn tag)
    (hsk : ValCovers interp S g pts shapeFn sk tsk) (hlen : sk.1.length = 32)
    (hpk : x25519PubBytesFast sk.1 = pkBs) :
    ValCovers interp S g pts shapeFn (vDhPkKnown tag sk pkBs) (DY.DiffieHellman.dhPk tsk) := by
  have hv : vDhPkKnown tag sk pkBs = vDhPk tag sk := by
    unfold vDhPkKnown vDhPk; rw [hpk]
  rw [hv]
  exact covers_vDhPk hReal hsh hsk hlen

theorem covers_vAgreeDhPkKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {tag pkTag1 pkTag2 : Nat} {sk1 sk2 : Val} {tsk1 tsk2 : DY.Bytes}
    {pk1Bs pk2Bs dhBs : HwBytes}
    (hsh : tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tsk2) tsk1)).shape = shapeFn tag)
    (hpk1_sh : pkTag1 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk1)).shape = shapeFn pkTag1)
    (hpk2_sh : pkTag2 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk2)).shape = shapeFn pkTag2)
    (hsk1_cov : ValCovers interp S g pts shapeFn sk1 tsk1)
    (hsk2_cov : ValCovers interp S g pts shapeFn sk2 tsk2)
    (hlen1 : sk1.1.length = 32) (hlen2 : sk2.1.length = 32)
    (hpk1 : x25519PubBytesFast sk1.1 = pk1Bs)
    (hpk2 : x25519PubBytesFast sk2.1 = pk2Bs)
    (hdh : x25519DhBytesFast sk1.1 pk2Bs = dhBs) :
    ValCovers interp S g pts shapeFn
      (vAgreeDhPkKnown tag pkTag1 pkTag2 sk1 sk2 pk1Bs pk2Bs dhBs)
      (agree (DY.DiffieHellman.dhPk tsk2) tsk1) := by
  have hv : vAgreeDhPkKnown tag pkTag1 pkTag2 sk1 sk2 pk1Bs pk2Bs dhBs =
      vAgreeDhPk tag pkTag1 pkTag2 sk1 sk2 := by
    unfold vAgreeDhPkKnown vAgreeDhPk; dsimp only; rw [hpk1, hpk2, hdh]
  rw [hv]
  exact covers_vAgreeDhPk hc hReal hsh hpk1_sh hpk2_sh hsk1_cov hsk2_cov hlen1 hlen2

theorem covers_vKdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {salt ikm : Val} {tsalt tikm : DY.Bytes}
    (hsh : tag ≠ 0 →
      (gamma' interp S g (DY.KdfExtract.kdfExtract tsalt tikm)).shape = shapeFn tag)
    (hs : ValCovers interp S g pts shapeFn salt tsalt)
    (hi : ValCovers interp S g pts shapeFn ikm tikm) :
    ValCovers interp S g pts shapeFn (vKdf tag salt ikm) (DY.KdfExtract.kdfExtract tsalt tikm) := by
  unfold vKdf
  dsimp only
  rw [hmacSha256Forced_eq]
  have hk := gamma'_kdfExtract_real S g hReal tsalt tikm
  refine ⟨by unfold gamma; rw [hk]; dsimp only [node]; rw [← gamma, ← gamma, hs.1, hi.1], ?_⟩
  rw [hk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨by change hmacSha256Fast salt.1 ikm.1 =
          hmacSha256Fast (gamma interp S g tsalt) (gamma interp S g tikm); rw [hs.1, hi.1],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
     fun h => Bool.noConfusion h⟩ (listCovers_append hs.2 hi.2)

theorem covers_vSymEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {k iv m : Val} {tk tiv tm : DY.Bytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc tk tiv tm)).shape = shapeFn tag)
    (hk : ValCovers interp S g pts shapeFn k tk)
    (hiv : ValCovers interp S g pts shapeFn iv tiv)
    (hm : ValCovers interp S g pts shapeFn m tm)
    (hk_len : k.1.length = 32) (hiv_len : 16 ≤ iv.1.length) :
    ValCovers interp S g pts shapeFn (vSymEnc tag k iv m) (DY.SymEnc.symEnc tk tiv tm) := by
  have hk32 : (gamma interp S g tk).length = 32 := by rw [hk.1]; exact hk_len
  have hiv16 : 16 ≤ (gamma interp S g tiv).length := by rw [hiv.1]; exact hiv_len
  have hse := gamma'_symEnc_real (m := tm) S g hReal hk32 hiv16
  refine ⟨by rw [gamma_symEnc_real (m := tm) S g hReal hk32 hiv16, hk.1, hiv.1, hm.1]; rfl, ?_⟩
  rw [hse]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcov3 : ListCovers pts shapeFn (k.2 ++ iv.2 ++ m.2)
      ((gamma' interp S g tk).memo ++ ((gamma' interp S g tiv).memo ++ (gamma' interp S g tm).memo)) := by
    rw [List.append_assoc]; exact listCovers_append hk.2 (listCovers_append hiv.2 hm.2)
  exact listCovers_cons
    ⟨by change aesCbcEncryptFast k.1 iv.1 m.1 =
          aesCbcEncryptFast (gamma interp S g tk) (gamma interp S g tiv) (gamma interp S g tm)
        rw [hk.1, hiv.1, hm.1],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
     fun h => Bool.noConfusion h⟩ hcov3

theorem covers_vKdfKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {salt ikm : Val} {tsalt tikm : DY.Bytes}
    {outBs : HwBytes}
    (hsh : tag ≠ 0 →
      (gamma' interp S g (DY.KdfExtract.kdfExtract tsalt tikm)).shape = shapeFn tag)
    (hs : ValCovers interp S g pts shapeFn salt tsalt)
    (hi : ValCovers interp S g pts shapeFn ikm tikm)
    (hout : hmacSha256Fast salt.1 ikm.1 = outBs) :
    ValCovers interp S g pts shapeFn (vKdfKnown tag salt ikm outBs)
      (DY.KdfExtract.kdfExtract tsalt tikm) := by
  have hv : vKdfKnown tag salt ikm outBs = vKdf tag salt ikm := by
    unfold vKdfKnown vKdf; dsimp only; rw [hmacSha256Forced_eq, hout]
  rw [hv]
  exact covers_vKdf hReal hsh hs hi

theorem covers_vSymEncKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {k iv m : Val} {tk tiv tm : DY.Bytes}
    {outBs : HwBytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc tk tiv tm)).shape = shapeFn tag)
    (hk : ValCovers interp S g pts shapeFn k tk)
    (hiv : ValCovers interp S g pts shapeFn iv tiv)
    (hm : ValCovers interp S g pts shapeFn m tm)
    (hk_len : k.1.length = 32) (hiv_len : 16 ≤ iv.1.length)
    (hout : aesCbcEncryptFast k.1 iv.1 m.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSymEncKnown tag k iv m outBs)
      (DY.SymEnc.symEnc tk tiv tm) := by
  have hv : vSymEncKnown tag k iv m outBs = vSymEnc tag k iv m := by
    unfold vSymEncKnown vSymEnc; dsimp only; rw [hout]
  rw [hv]
  exact covers_vSymEnc hReal hsh hk hiv hm hk_len hiv_len

theorem covers_vTrunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {tag : Nat} {a : Val} {ta : DY.Bytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.Trunc.trunc8 ta)).shape = shapeFn tag)
    (ha : ValCovers interp S g pts shapeFn a ta) :
    ValCovers interp S g pts shapeFn (vTrunc8 tag a) (DY.Trunc.trunc8 ta) := by
  have ht8 := gamma'_trunc8 interp S g ta
  refine ⟨by rw [gamma_trunc8, ha.1]; rfl, ?_⟩
  rw [ht8]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨by change a.1.take 8 = (gamma interp S g ta).take 8; rw [ha.1],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
     fun h => Bool.noConfusion h⟩ ha.2

theorem covers_vVariant0 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {k : Val} {tk : DY.Bytes} (ver : Fin 4)
    (hk : ValCovers interp S g pts shapeFn k tk) :
    ValCovers interp S g pts shapeFn (vVariant0 k ver)
      (({ key := tk, variation := ver, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack) := by
  have hv0 := gamma'_variant_pack interp S g tk ver 0
  have ht0 : DY.Libsignal.Refinement.torsionShift interp (gamma' interp S g tk).bytes 0 =
      gamma interp S g tk := rfl
  refine ⟨by unfold gamma; rw [hv0]; dsimp only [node]; rw [ht0, hk.1]; rfl, ?_⟩
  rw [hv0]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_cons ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩ hk.2
  · change variantBytes k.1 ver = _; rw [ht0, hk.1]
  · rw [assumedInjective_variant]; intro h; cases h

theorem covers_vTrWireKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {rk ct pq : Val} {ver : UInt8} {trk : DY.Bytes} {c pc : UInt32} {tct tpq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {wireBytes : HwBytes}
    (hγw : gamma interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) = wireBytes)
    (hrk : ValCovers interp S g pts shapeFn rk trk)
    (hct : ValCovers interp S g pts shapeFn ct tct)
    (hpq : ValCovers interp S g pts shapeFn pq tpq) :
    ValCovers interp S g pts shapeFn (vTrWireKnown rk ct pq wireBytes)
      (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) := by
  have htw := gamma'_trWireMsg interp S g ver trk c pc tct tpq ev
  have hbytes_w : (gamma' interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev)).bytes =
      wireBytes := hγw
  rw [htw] at hbytes_w
  refine ⟨hγw, ?_⟩
  rw [htw]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcov3 : ListCovers pts shapeFn (rk.2 ++ ct.2 ++ pq.2)
      ((gamma' interp S g trk).memo ++ ((gamma' interp S g tct).memo ++ (gamma' interp S g tpq).memo)) := by
    rw [List.append_assoc]; exact listCovers_append hrk.2 (listCovers_append hct.2 hpq.2)
  refine listCovers_cons ⟨hbytes_w.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩ hcov3
  rw [assumedInjective_trWireMsg]; intro h; cases h

theorem covers_vKemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {sk : Val} {tsk : DY.Bytes} {pkBytes : HwBytes}
    (hγpk : gamma interp S g (DY.PQKem.kemPk tsk) = pkBytes)
    (hsk : ValCovers interp S g pts shapeFn sk tsk) :
    ValCovers interp S g pts shapeFn (vKemPk sk pkBytes) (DY.PQKem.kemPk tsk) := by
  refine ⟨hγpk, ?_⟩
  rw [gamma'_kemPk]
  simpa [vKemPk, opaqueNode] using hsk.2

private theorem interp_kyberEncaps_of_encaps_eq {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {pkBs eBs ctBs ssBs : HwBytes}
    (hpk : pkBs.length = 1568) (he : eBs.length = 32)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pkBs eBs = (ctBs, ssBs)) :
    interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pkBs, eBs] = some (ctBs ++ ssBs) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨pkBs, hpk⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨eBs, he⟩
  have henc_i := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pkBs, eBs] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc_i
  have hf : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = ctBs :=
    congrArg Prod.fst hEnc
  have hs : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = ssBs :=
    congrArg Prod.snd hEnc
  rw [hf, hs] at henc_i
  exact henc_i

theorem covers_vKemEncapFstKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {pk e : Val} {tpk te : DY.Bytes}
    {ctBs ssBs : HwBytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap tpk te).1).shape = shapeFn tag)
    (hpk : ValCovers interp S g pts shapeFn pk tpk)
    (he : ValCovers interp S g pts shapeFn e te)
    (hpk_len : pk.1.length = 1568) (he_len : e.1.length = 32) (hct_len : ctBs.length = 1568)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pk.1 e.1 = (ctBs, ssBs)) :
    ValCovers interp S g pts shapeFn (vKemEncapFstKnown tag pk e ctBs)
      (DY.PQKem.kemEncap tpk te).1 := by
  have hpk1568 : (gamma interp S g tpk).length = 1568 := by rw [hpk.1]; exact hpk_len
  have he32 : (gamma interp S g te).length = 32 := by rw [he.1]; exact he_len
  have henc_eq : CryptoGames.MLKEM.kyber1024Encaps (gamma interp S g tpk) (gamma interp S g te) =
      (ctBs, ssBs) := by rw [hpk.1, he.1]; exact hEnc
  have henc := interp_kyberEncaps_of_encaps_eq hReal hpk1568 he32 henc_eq
  have hk1 : gamma' interp S g (DY.PQKem.kemEncap tpk te).1 =
      let cp := gamma' interp S g tpk
      let ce := gamma' interp S g te
      node ctBs (DY.PQKem.kemEncap tpk te).1 (DY.PQKem.kemEncap cp.shape ce.shape).1 [cp, ce] := by
    unfold gamma'
    change ((({ pk := tpk, entropy := te } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)]
    dsimp only [concretizeKemEncap]
    change (if (gamma interp S g te).length = 32 then _ else _) = _
    simp only [he32, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S g tpk, gamma interp S g te]).getD []).take 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.take_left' hct_len]; rfl
  refine ⟨by unfold gamma; rw [hk1]; rfl, ?_⟩
  rw [hk1]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨rfl, fun _ => rfl, fun hnz => by have := hsh hnz; rw [hk1] at this; exact this,
     fun h => Bool.noConfusion h⟩ (listCovers_append hpk.2 he.2)

theorem covers_vKemEncapSndKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {tag : Nat} {pk e : Val} {tpk te : DY.Bytes}
    {ctBs ssBs : HwBytes}
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap tpk te).2).shape = shapeFn tag)
    (hpk : ValCovers interp S g pts shapeFn pk tpk)
    (he : ValCovers interp S g pts shapeFn e te)
    (hpk_len : pk.1.length = 1568) (he_len : e.1.length = 32) (hct_len : ctBs.length = 1568)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pk.1 e.1 = (ctBs, ssBs)) :
    ValCovers interp S g pts shapeFn (vKemEncapSndKnown tag pk e ssBs)
      (DY.PQKem.kemEncap tpk te).2 := by
  have hpk1568 : (gamma interp S g tpk).length = 1568 := by rw [hpk.1]; exact hpk_len
  have he32 : (gamma interp S g te).length = 32 := by rw [he.1]; exact he_len
  have henc_eq : CryptoGames.MLKEM.kyber1024Encaps (gamma interp S g tpk) (gamma interp S g te) =
      (ctBs, ssBs) := by rw [hpk.1, he.1]; exact hEnc
  have henc := interp_kyberEncaps_of_encaps_eq hReal hpk1568 he32 henc_eq
  have hk2 : gamma' interp S g (DY.PQKem.kemEncap tpk te).2 =
      let cp := gamma' interp S g tpk
      let ce := gamma' interp S g te
      node ssBs (DY.PQKem.kemEncap tpk te).2 (DY.PQKem.kemEncap cp.shape ce.shape).2 [cp, ce] := by
    unfold gamma'
    change ((({ pk := tpk, entropy := te } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
    dsimp only [concretizeKemSS]
    change (if (gamma interp S g te).length = 32 then _ else _) = _
    simp only [he32, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S g tpk, gamma interp S g te]).getD []).drop 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.drop_left' hct_len]; rfl
  refine ⟨by unfold gamma; rw [hk2]; rfl, ?_⟩
  rw [hk2]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨rfl, fun _ => rfl, fun hnz => by have := hsh hnz; rw [hk2] at this; exact this,
     fun h => Bool.noConfusion h⟩ (listCovers_append hpk.2 he.2)

theorem covers_vSpqrInitKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {a p : Val} {ta tp : DY.Bytes} {outBs : HwBytes}
    (ha : ValCovers interp S g pts shapeFn a ta)
    (hp : ValCovers interp S g pts shapeFn p tp)
    (hout : spqrInitFast a.1 p.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrInitKnown a p outBs) (DY.Spqr.spqrInit ta tp) := by
  have hsi := gamma'_spqrInit_real interp g hSpqr ta tp
  refine ⟨by unfold gamma; rw [hsi]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, ha.1, hp.1, hout]; rfl, ?_⟩
  rw [hsi]; simpa [vSpqrInitKnown, opaqueNode] using listCovers_append ha.2 hp.2

theorem covers_vSpqrChainKeyKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {a p i : Val} {ta tp ti : DY.Bytes} {rawKeyBs : HwBytes}
    (ha : ValCovers interp S g pts shapeFn a ta)
    (hp : ValCovers interp S g pts shapeFn p tp)
    (hi : ValCovers interp S g pts shapeFn i ti)
    (hkey : spqrChainKeyFast a.1 p.1 i.1 = rawKeyBs) :
    ValCovers interp S g pts shapeFn (vSpqrChainKeyKnown a p i rawKeyBs)
      (DY.Spqr.spqrChainKey ta tp ti) := by
  have hsc := gamma'_spqrChainKey_real interp g hSpqr ta tp ti
  refine ⟨by unfold gamma; rw [hsc]; dsimp only [spqrKeyNode, opaqueNode]
             rw [← gamma, ← gamma, ← gamma, ha.1, hp.1, hi.1, hkey]; rfl, ?_⟩
  rw [hsc]
  simp only [vSpqrChainKeyKnown, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.append_assoc]
  exact listCovers_append ha.2 (listCovers_append hp.2 hi.2)

theorem covers_vSpqrSendStateKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {st c : Val} {tst tc : DY.Bytes} {outBs : HwBytes}
    (hst : ValCovers interp S g pts shapeFn st tst)
    (hc : ValCovers interp S g pts shapeFn c tc)
    (hok : spqrSendFuelOk defaultKyberFuel st.1 c.1 = true)
    (hout : spqrSendStateFast defaultKyberFuel st.1 c.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrSendStateKnown st c outBs)
      (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g tst) (gamma interp S g tc) = true := by
    rwa [hst.1, hc.1]
  have hss := gamma'_spqrSendState_real interp g hSpqr hok'
  refine ⟨by unfold gamma; rw [hss]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hst.1, hc.1, hout]; rfl, ?_⟩
  rw [hss]; simpa [vSpqrSendStateKnown, opaqueNode] using listCovers_append hst.2 hc.2

theorem covers_vSpqrSendStateReal {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {st c : Val} {tst tc : DY.Bytes} {outBs : HwBytes}
    (hst : ValCovers interp S g pts shapeFn st tst)
    (hc : ValCovers interp S g pts shapeFn c tc)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState st.1 c.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrSendStateKnown st c outBs)
      (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hss : gamma' interp S g (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      opaqueNode outBs [gamma' interp S g tst, gamma' interp S g tc] := by
    have hst_b : (gamma' interp S g tst).bytes = st.1 := hst.1
    have hc_b : (gamma' interp S g tc).bytes = c.1 := hc.1
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]
    dsimp only [concretizeSpqrSendState]
    exact congrArg (fun x => opaqueNode x [gamma' interp S g tst, gamma' interp S g tc])
      ((congrFun (congrFun hSpqr.2.2.1 _) _).trans
        ((congrArg₂ Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState hst_b hc_b).trans hout))
  refine ⟨by unfold gamma; rw [hss]; rfl, ?_⟩
  rw [hss]; simpa [vSpqrSendStateKnown, opaqueNode] using listCovers_append hst.2 hc.2

theorem covers_vSpqrSendMsgKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {st c : Val} {tst tc : DY.Bytes} {outBs : HwBytes}
    (hst : ValCovers interp S g pts shapeFn st tst)
    (hc : ValCovers interp S g pts shapeFn c tc)
    (hok : spqrSendFuelOk defaultKyberFuel st.1 c.1 = true)
    (hout : spqrSendMsgFast defaultKyberFuel st.1 c.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrSendMsgKnown st c outBs)
      (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g tst) (gamma interp S g tc) = true := by
    rwa [hst.1, hc.1]
  have hsm := gamma'_spqrSendMsg_real interp g hSpqr hok'
  refine ⟨by unfold gamma; rw [hsm]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hst.1, hc.1, hout]; rfl, ?_⟩
  rw [hsm]; simpa [vSpqrSendMsgKnown, opaqueNode] using listCovers_append hst.2 hc.2

theorem covers_vSpqrSendMsgReal {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {st c : Val} {tst tc : DY.Bytes} {outBs : HwBytes}
    (hst : ValCovers interp S g pts shapeFn st tst)
    (hc : ValCovers interp S g pts shapeFn c tc)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg st.1 c.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrSendMsgKnown st c outBs)
      (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hsm : gamma' interp S g (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      opaqueNode outBs [gamma' interp S g tst, gamma' interp S g tc] := by
    have hst_b : (gamma' interp S g tst).bytes = st.1 := hst.1
    have hc_b : (gamma' interp S g tc).bytes = c.1 := hc.1
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
    dsimp only [concretizeSpqrSendMsg]
    exact congrArg (fun x => opaqueNode x [gamma' interp S g tst, gamma' interp S g tc])
      ((congrFun (congrFun hSpqr.2.2.2.2.1 _) _).trans
        ((congrArg₂ Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg hst_b hc_b).trans hout))
  refine ⟨by unfold gamma; rw [hsm]; rfl, ?_⟩
  rw [hsm]; simpa [vSpqrSendMsgKnown, opaqueNode] using listCovers_append hst.2 hc.2

theorem covers_vSpqrRecvStateKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hSpqr : RealSpqrSemantics S) {st m : Val} {tst tm : DY.Bytes} {outBs : HwBytes}
    (hst : ValCovers interp S g pts shapeFn st tst)
    (hm : ValCovers interp S g pts shapeFn m tm)
    (hok : spqrRecvFuelOk defaultKyberFuel st.1 m.1 = true)
    (hout : spqrRecvStateFast defaultKyberFuel st.1 m.1 = outBs) :
    ValCovers interp S g pts shapeFn (vSpqrRecvStateKnown st m outBs)
      (({ st := tst, msg := tm } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S g tst) (gamma interp S g tm) = true := by
    rwa [hst.1, hm.1]
  have hrs := gamma'_spqrRecvState_real interp g hSpqr hok'
  refine ⟨by unfold gamma; rw [hrs]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hst.1, hm.1, hout]; rfl, ?_⟩
  rw [hrs]; simpa [vSpqrRecvStateKnown, opaqueNode] using listCovers_append hst.2 hm.2

/-! ### Pure `Comparse` `Val` Builders (`vSerializePqxdh`, Alice & Bob `TRState` Proxy Roots) -/

@[expose] def vEmpty : Val := vLit []
@[expose] def vBool (b : Bool) : List Val := [vLit (if b then [1#8] else [0#8])]

@[expose] def vSlowNat : Nat → List Val
  | 0 => vBool false
  | n + 1 => vBool true ++ vSlowNat n

@[expose] def aliceUtf8Bytes : HwBytes := [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8]
@[expose] def bobUtf8Bytes : HwBytes := [0x62#8, 0x6f#8, 0x62#8]

@[expose] def vParticipant (isAlice : Bool) : List Val :=
  if isAlice then vSlowNat 5 ++ [vLit aliceUtf8Bytes]
  else vSlowNat 3 ++ [vLit bobUtf8Bytes]

@[expose] def vConcatPrefixes : List Val → Val → Val
  | [], s => s
  | p :: ps, s => vConcat p (vConcatPrefixes ps s)

@[expose] def vSerializePqxdh (isAlice : Bool) (kind : DY.Libsignal.PQXDH.KeyKind) (sk : Val) : Val :=
  let (b1, b2) := kind.toBits
  vDedup (vConcatPrefixes (vParticipant isAlice ++ (vBool b1 ++ vBool b2)) sk)

@[expose] def u32SmallBytes : List HwBytes :=
  [ [0#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 1#8],
    [1#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 2#8],
    [2#8, 0#8, 0#8, 0#8] ]

@[expose] def u32SmallCands : List CandEntry :=
  u32SmallBytes.map fun bs => { shapeTag := 0, ai := false, isPt := false, bytes := bs }

@[expose] def recvTailValOf (crIdx : Nat) (bs4 : HwBytes) : Val :=
  vConcat (vLit bs4) (vConcatPrefixes (vSlowNat crIdx) vEmpty)

@[expose] def recvTailCands (crIdx : Nat) : List CandEntry :=
  u32SmallBytes.flatMap fun bs4 => (recvTailValOf crIdx bs4).2

@[expose] def singleRecvAnchorSfxs (crIdx : Nat) (cChainKeyBs : HwBytes) : List HwBytes :=
  u32SmallBytes.map fun bs4 => cChainKeyBs ++ (recvTailValOf crIdx bs4).1

@[expose] def singleRecvTrStateCands (partIsAlice peerIsAlice : Bool)
    (myIk peerIk rk dhs cks sid : Val) (rIdx : Nat)
    (spqr cRatchetKey cChainKey : Val) (crIdx : Nat) : List CandEntry :=
  dedupCands
    ((((vBool true ++ vBool false ++
        vParticipant partIsAlice ++ vParticipant peerIsAlice ++
        [myIk, peerIk, rk, dhs, cks]) ++
       ([sid] ++ vSlowNat rIdx ++ [spqr, vEmpty, cChainKey]) ++
       [cRatchetKey, cChainKey] ++
       vSlowNat crIdx).flatMap Prod.snd) ++
     u32SmallCands ++ recvTailCands crIdx)

@[expose] def withSingleRecvTrStateCands {α : Type} (partIsAlice peerIsAlice : Bool)
    (myIk peerIk rk dhs cks sid : Val) (rIdx : Nat)
    (spqr cRatchetKey cChainKey : Val) (crIdx : Nat) (k : List CandEntry → α) : α :=
  withDedupCands
    ((((vBool true ++ vBool false ++
        vParticipant partIsAlice ++ vParticipant peerIsAlice ++
        [myIk, peerIk, rk, dhs, cks]) ++
       ([sid] ++ vSlowNat rIdx ++ [spqr, vEmpty, cChainKey]) ++
       [cRatchetKey, cChainKey] ++
       vSlowNat crIdx).flatMap Prod.snd) ++
     u32SmallCands ++ recvTailCands crIdx) [] k

theorem withSingleRecvTrStateCands_eq {α : Type} (partIsAlice peerIsAlice : Bool)
    (myIk peerIk rk dhs cks sid : Val) (rIdx : Nat)
    (spqr cRatchetKey cChainKey : Val) (crIdx : Nat) (k : List CandEntry → α) :
    withSingleRecvTrStateCands partIsAlice peerIsAlice myIk peerIk rk dhs cks sid rIdx
      spqr cRatchetKey cChainKey crIdx k =
    k (singleRecvTrStateCands partIsAlice peerIsAlice myIk peerIk rk dhs cks sid rIdx
      spqr cRatchetKey cChainKey crIdx) := by
  unfold withSingleRecvTrStateCands singleRecvTrStateCands dedupCands
  rw [withDedupCands_eq]

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

private theorem bool_serialize_eq_lit (b : Bool) :
    (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
      [DY.Literal.literalToBytes (if b then ⟨#[1]⟩ else ⟨#[0]⟩)] := by
  obtain ⟨_, _, rfl, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head b
  exact hser

private theorem ofByteArray_bool_lit (b : Bool) :
    ofByteArray (if b then (⟨#[1]⟩ : ByteArray) else ⟨#[0]⟩) =
      if b then [1#8] else [0#8] := by
  cases b <;> decide +kernel

theorem covers_vEmpty {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} :
    ValCovers interp S g pts shapeFn vEmpty (Comparse.BytesLike.empty (Bytes := DY.Bytes)) :=
  covers_vLitBytes rfl

theorem covers_vBool {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} (b : Bool) :
    List.Forall₂ (ValCovers interp S g pts shapeFn) (vBool b)
      ((Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) := by
  rw [bool_serialize_eq_lit]
  exact .cons (covers_vLitBytes (ofByteArray_bool_lit b)) .nil

theorem covers_vSlowNat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} :
    ∀ n : Nat,
      List.Forall₂ (ValCovers interp S g pts shapeFn) (vSlowNat n)
        ((Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n)
  | 0 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero]
    exact covers_vBool false
  | n + 1 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ]
    exact forall₂_append_local (covers_vBool true) (covers_vSlowNat n)

theorem covers_u32Small {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {n : UInt32}
    (hn : n = 0 ∨ n = 1 ∨ n = 2) :
    ListCovers pts shapeFn u32SmallCands
      (((Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize n).flatMap
        fun t => (gamma' interp S g t).memo) := by
  obtain ⟨ba, _, hcases, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.uint32_serialize_singleton_head n hn
  rw [hser]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact listCovers_mono (by simp [vLit, u32SmallCands, u32SmallBytes])
      (covers_vLitBytes (bs := [0#8, 0#8, 0#8, 0#8]) (by decide +kernel)).2
  · exact listCovers_mono (by simp [vLit, u32SmallCands, u32SmallBytes])
      (covers_vLitBytes (bs := [0#8, 0#8, 0#8, 1#8]) (by decide +kernel)).2
  · exact listCovers_mono (by simp [vLit, u32SmallCands, u32SmallBytes])
      (covers_vLitBytes (bs := [1#8, 0#8, 0#8, 0#8]) (by decide +kernel)).2
  · exact listCovers_mono (by simp [vLit, u32SmallCands, u32SmallBytes])
      (covers_vLitBytes (bs := [0#8, 0#8, 0#8, 2#8]) (by decide +kernel)).2
  · exact listCovers_mono (by simp [vLit, u32SmallCands, u32SmallBytes])
      (covers_vLitBytes (bs := [2#8, 0#8, 0#8, 0#8]) (by decide +kernel)).2

private theorem toUTF8_eq_utf8Encode (s : String) : s.toUTF8 = s.toList.utf8Encode := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]

private theorem alice_utf8_eq : ofByteArray "alice".toUTF8 = aliceUtf8Bytes := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem bob_utf8_eq : ofByteArray "bob".toUTF8 = bobUtf8Bytes := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel

theorem covers_vParticipant {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} (isAlice : Bool) {s : String}
    (hs : s = if isAlice then "alice" else "bob") :
    List.Forall₂ (ValCovers interp S g pts shapeFn) (vParticipant isAlice)
      ((Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) := by
  subst hs
  cases isAlice
  · simp only [vParticipant, Bool.false_eq_true, ↓reduceIte]
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bob_utf8_sizes.1]
    exact forall₂_append_local (covers_vSlowNat 3) (.cons (covers_vLitBytes bob_utf8_eq) .nil)
  · simp only [vParticipant, ↓reduceIte]
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.alice_utf8_sizes.1]
    exact forall₂_append_local (covers_vSlowNat 5) (.cons (covers_vLitBytes alice_utf8_eq) .nil)

theorem covers_vConcatPrefixes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} :
    ∀ {psV : List Val} {ps : List DY.Bytes} {sV : Val} {s : DY.Bytes},
      List.Forall₂ (ValCovers interp S g pts shapeFn) psV ps →
      ValCovers interp S g pts shapeFn sV s →
      ValCovers interp S g pts shapeFn (vConcatPrefixes psV sV) (Comparse.concatPrefixes ps s)
  | _, _, _, _, .nil, hs => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
    exact hs
  | _, _, _, _, .cons hp hps, hs => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    exact covers_vConcat hp (covers_vConcatPrefixes hps hs)

theorem covers_vSerializePqxdh {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (isAlice : Bool) {part : String} (hpart : part = if isAlice then "alice" else "bob")
    (kind : DY.Libsignal.PQXDH.KeyKind) {skV : Val} {sk : DY.Bytes}
    (hsk : ValCovers interp S g pts shapeFn skV sk) :
    ValCovers interp S g pts shapeFn (vSerializePqxdh isAlice kind skV)
      (DY.Comparse.serialize (⟨part, { kind := kind, sk := sk }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
  exact valCovers_dedup <| covers_vConcatPrefixes
    (forall₂_append_local (covers_vParticipant isAlice hpart)
      (forall₂_append_local (covers_vBool kind.toBits.1) (covers_vBool kind.toBits.2)))
    hsk

theorem covers_recvTail {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cLast : RecvChain} (hidx : cLast.index = 0 ∨ cLast.index = 1 ∨ cLast.index = 2) :
    (∃ bs4 ∈ u32SmallBytes,
      gamma interp S g (recvTailTerm cLast) = (recvTailValOf cLast.rIdx bs4).1) ∧
    ListCovers pts shapeFn (recvTailCands cLast.rIdx)
      (gamma' interp S g (recvTailTerm cLast)).memo := by
  unfold recvTailTerm
  obtain ⟨ba, _, hcases, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.uint32_serialize_singleton_head
      cLast.index hidx
  rw [hser, List.singleton_append,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
  have htail := covers_vConcatPrefixes (interp := interp) (S := S) (g := g)
    (pts := pts) (shapeFn := shapeFn) (covers_vSlowNat cLast.rIdx) covers_vEmpty
  have hstep : ∀ {bs4 : HwBytes}, bs4 ∈ u32SmallBytes → ofByteArray ba = bs4 →
      (∃ bs4' ∈ u32SmallBytes,
        gamma interp S g
          (DY.Concat.concat (DY.Literal.literalToBytes ba)
            (Comparse.concatPrefixes
              (Comparse.NonExtensibleMessageFormat.slowNat.serialize cLast.rIdx)
              Comparse.BytesLike.empty)) = (recvTailValOf cLast.rIdx bs4').1) ∧
      ListCovers pts shapeFn (recvTailCands cLast.rIdx)
        (gamma' interp S g
          (DY.Concat.concat (DY.Literal.literalToBytes ba)
            (Comparse.concatPrefixes
              (Comparse.NonExtensibleMessageFormat.slowNat.serialize cLast.rIdx)
              Comparse.BytesLike.empty))).memo := by
    intro bs4 hmem hob
    have hv := covers_vConcat (covers_vLitBytes hob) htail
    refine ⟨⟨bs4, hmem, hv.1⟩, listCovers_mono ?_ hv.2⟩
    intro c hc
    exact List.mem_flatMap.mpr ⟨bs4, hmem, hc⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hstep (bs4 := [0#8, 0#8, 0#8, 0#8]) (by simp [u32SmallBytes]) (by decide +kernel)
  · exact hstep (bs4 := [0#8, 0#8, 0#8, 1#8]) (by simp [u32SmallBytes]) (by decide +kernel)
  · exact hstep (bs4 := [1#8, 0#8, 0#8, 0#8]) (by simp [u32SmallBytes]) (by decide +kernel)
  · exact hstep (bs4 := [0#8, 0#8, 0#8, 2#8]) (by simp [u32SmallBytes]) (by decide +kernel)
  · exact hstep (bs4 := [2#8, 0#8, 0#8, 0#8]) (by simp [u32SmallBytes]) (by decide +kernel)

private theorem listCovers_forall₂_flatMap {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {vs : List Val} {ts : List DY.Bytes}
    (hf : List.Forall₂ (ValCovers interp S g pts shapeFn) vs ts) :
    ListCovers pts shapeFn (vs.flatMap Prod.snd)
      (ts.flatMap fun t => (gamma' interp S g t).memo) := by
  induction hf with
  | nil => exact listCovers_nil _ _ _
  | cons hv _ ih =>
    simp only [List.flatMap_cons]
    exact listCovers_append hv.2 ih

private theorem listCovers_flatMap_append {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs : List CandEntry} {ts₁ ts₂ : List DY.Bytes}
    (h₁ : ListCovers pts shapeFn cs (ts₁.flatMap fun t => (gamma' interp S g t).memo))
    (h₂ : ListCovers pts shapeFn cs (ts₂.flatMap fun t => (gamma' interp S g t).memo)) :
    ListCovers pts shapeFn cs ((ts₁ ++ ts₂).flatMap fun t => (gamma' interp S g t).memo) := by
  intro x hx
  rw [List.flatMap_append, List.mem_append] at hx
  exact hx.elim (h₁ x) (h₂ x)

theorem covers_singleRecvTrStateProxyRoots {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    {partIsAlice peerIsAlice : Bool}
    {myIkV peerIkV rkV dhsV cksV sidV spqrV cRkV cCkV : Val}
    (hpart : ls.participant = if partIsAlice then "alice" else "bob")
    (hpeer : ls.state.peer = if peerIsAlice then "alice" else "bob")
    (hrecv : ls.state.recv = [cLast])
    (hns : ls.state.ns = 0 ∨ ls.state.ns = 1 ∨ ls.state.ns = 2)
    (hpn : ls.state.pn = 0 ∨ ls.state.pn = 1 ∨ ls.state.pn = 2)
    (hcIdx : cLast.index = 0 ∨ cLast.index = 1 ∨ cLast.index = 2)
    (hmyIk : ValCovers interp S g pts shapeFn myIkV ls.state.myIk)
    (hpeerIk : ValCovers interp S g pts shapeFn peerIkV ls.state.peerIk)
    (hrk : ValCovers interp S g pts shapeFn rkV ls.state.rk)
    (hdhs : ValCovers interp S g pts shapeFn dhsV ls.state.dhs)
    (hcks : ValCovers interp S g pts shapeFn cksV ls.state.cks)
    (hsid : ValCovers interp S g pts shapeFn sidV ls.state.sid)
    (hspqr : ValCovers interp S g pts shapeFn spqrV ls.state.spqr)
    (hcRk : ValCovers interp S g pts shapeFn cRkV cLast.ratchetKey)
    (hcCk : ValCovers interp S g pts shapeFn cCkV cLast.chainKey) :
    ((gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
      singleRecvAnchorSfxs cLast.rIdx cCkV.1) ∧
    ListCovers pts shapeFn
      (singleRecvTrStateCands partIsAlice peerIsAlice myIkV peerIkV rkV dhsV cksV sidV
        ls.state.rIdx spqrV cRkV cCkV cLast.rIdx)
      ((trStateProxyRoots ls).flatMap fun t => (gamma' interp S g t).memo) := by
  obtain ⟨⟨bs4, hbs4_mem, hγ_tail⟩, hcTail⟩ :=
    covers_recvTail (interp := interp) (S := S) (g := g) (pts := pts) (shapeFn := shapeFn) hcIdx
  have hanc : (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
      singleRecvAnchorSfxs cLast.rIdx cCkV.1 := by
    unfold stateAnchorPair singleRecvAnchorSfxs
    rw [hrecv]
    simp only [List.getLast?_singleton]
    rw [hcCk.1, hγ_tail]
    exact List.mem_map.mpr ⟨bs4, hbs4_mem, rfl⟩
  refine ⟨hanc, ?_⟩
  let vsHead := vBool true ++ vBool false ++ vParticipant partIsAlice ++ vParticipant peerIsAlice ++
    [myIkV, peerIkV, rkV, dhsV, cksV]
  let vsMid := [sidV] ++ vSlowNat ls.state.rIdx ++ [spqrV, vEmpty, cCkV]
  let vsEnd1 := [cRkV, cCkV]
  let vsEnd2 := vSlowNat cLast.rIdx
  let csRaw := ((vsHead ++ vsMid ++ vsEnd1 ++ vsEnd2).flatMap Prod.snd) ++
    u32SmallCands ++ recvTailCands cLast.rIdx
  let tsHead : List DY.Bytes :=
    Comparse.NonExtensibleMessageFormat.bool.serialize true ++
    Comparse.NonExtensibleMessageFormat.bool.serialize false ++
    Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
    Comparse.NonExtensibleMessageFormat.slowString.serialize ls.state.peer ++
    [ls.state.myIk, ls.state.peerIk, ls.state.rk, ls.state.dhs, ls.state.cks]
  let tsMid : List DY.Bytes :=
    [ls.state.sid] ++
    Comparse.NonExtensibleMessageFormat.slowNat.serialize ls.state.rIdx ++
    [ls.state.spqr, Comparse.BytesLike.empty, cLast.chainKey]
  let tsEnd1 : List DY.Bytes := [cLast.ratchetKey, cLast.chainKey]
  let tsEnd2 : List DY.Bytes := Comparse.NonExtensibleMessageFormat.slowNat.serialize cLast.rIdx
  have hHead := listCovers_forall₂_flatMap (vs := vsHead) (ts := tsHead) <|
    forall₂_append_local
      (forall₂_append_local
        (forall₂_append_local
          (forall₂_append_local (covers_vBool true) (covers_vBool false))
          (covers_vParticipant partIsAlice hpart))
        (covers_vParticipant peerIsAlice hpeer))
      (.cons hmyIk (.cons hpeerIk (.cons hrk (.cons hdhs (.cons hcks .nil)))))
  have hMid := listCovers_forall₂_flatMap (vs := vsMid) (ts := tsMid) <|
    forall₂_append_local
      (forall₂_append_local (.cons hsid .nil) (covers_vSlowNat ls.state.rIdx))
      (.cons hspqr (.cons covers_vEmpty (.cons hcCk .nil)))
  have hEnd1 := listCovers_forall₂_flatMap (vs := vsEnd1) (ts := tsEnd1)
    (.cons hcRk (.cons hcCk .nil))
  have hEnd2 := listCovers_forall₂_flatMap (interp := interp) (S := S) (g := g)
    (pts := pts) (shapeFn := shapeFn) (vs := vsEnd2) (ts := tsEnd2)
    (covers_vSlowNat cLast.rIdx)
  have hcHead : ListCovers pts shapeFn (dedupCands csRaw)
      (tsHead.flatMap fun t => (gamma' interp S g t).memo) :=
    listCovers_mono (fun _ hc => mem_dedupCands <| List.mem_append_left _ <|
      List.mem_append_left _ <| by
        simp only [List.flatMap_append]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))) hHead
  have hcMid : ListCovers pts shapeFn (dedupCands csRaw)
      (tsMid.flatMap fun t => (gamma' interp S g t).memo) :=
    listCovers_mono (fun _ hc => mem_dedupCands <| List.mem_append_left _ <|
      List.mem_append_left _ <| by
        simp only [List.flatMap_append]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))) hMid
  have hcEnd1 : ListCovers pts shapeFn (dedupCands csRaw)
      (tsEnd1.flatMap fun t => (gamma' interp S g t).memo) :=
    listCovers_mono (fun _ hc => mem_dedupCands <| List.mem_append_left _ <|
      List.mem_append_left _ <| by
        simp only [List.flatMap_append]
        exact List.mem_append_left _ (List.mem_append_right _ hc)) hEnd1
  have hcEnd2 : ListCovers pts shapeFn (dedupCands csRaw)
      (tsEnd2.flatMap fun t => (gamma' interp S g t).memo) :=
    listCovers_mono (fun _ hc => mem_dedupCands <| List.mem_append_left _ <|
      List.mem_append_left _ <| by
        simp only [List.flatMap_append]
        exact List.mem_append_right _ hc) hEnd2
  have hcU32 : ∀ {u : UInt32}, (u = 0 ∨ u = 1 ∨ u = 2) →
      ListCovers pts shapeFn (dedupCands csRaw)
        ((Comparse.NonExtensibleMessageFormat.uint32.serialize u).flatMap
          fun t => (gamma' interp S g t).memo) := fun hu =>
    listCovers_mono
      (fun _ hc => mem_dedupCands (List.mem_append_left _ (List.mem_append_right _ hc)))
      (covers_u32Small hu)
  have hcTail' : ListCovers pts shapeFn (dedupCands csRaw)
      ([recvTailTerm cLast].flatMap fun t => (gamma' interp S g t).memo) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mono (fun _ hc => mem_dedupCands (List.mem_append_right _ hc)) hcTail
  have hRootsEq : trStateProxyRoots ls =
      tsHead ++
      Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.ns ++
      Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.pn ++
      tsMid ++
      [recvTailTerm cLast] ++
      tsEnd1 ++
      Comparse.NonExtensibleMessageFormat.uint32.serialize cLast.index ++
      tsEnd2 := by
    unfold trStateProxyRoots stateAnchorPair
    dsimp only
    rw [hrecv]
    simp only [List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil,
      tsHead, tsMid, tsEnd1, tsEnd2, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil]
  rw [hRootsEq]
  unfold singleRecvTrStateCands
  change ListCovers pts shapeFn (dedupCands csRaw) _
  exact listCovers_flatMap_append
    (listCovers_flatMap_append
      (listCovers_flatMap_append
        (listCovers_flatMap_append
          (listCovers_flatMap_append
            (listCovers_flatMap_append
              (listCovers_flatMap_append hcHead (hcU32 hns))
              (hcU32 hpn))
            hcMid)
          hcTail')
        hcEnd1)
      (hcU32 hcIdx))
    hcEnd2

/-! ## 5. SPQR Coin Pins (`cl₁`, `cl₅`), Call-2 `SendingEk` Invariance (`cl₂`), & `spqr₂'` Pin -/

@[expose] def zeroSaltBytes : HwBytes := List.replicate 32 0#8
@[expose] def ff32Bytes : HwBytes := List.replicate 32 0xff#8
@[expose] def pqxdhLabelBytes : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x54#8, 0x65#8, 0x78#8, 0x74#8,
   0x5f#8, 0x58#8, 0x32#8, 0x35#8, 0x35#8, 0x31#8, 0x39#8, 0x5f#8, 0x53#8, 0x48#8, 0x41#8,
   0x2d#8, 0x32#8, 0x35#8, 0x36#8, 0x5f#8, 0x43#8, 0x52#8, 0x59#8, 0x53#8, 0x54#8, 0x41#8,
   0x4c#8, 0x53#8, 0x2d#8, 0x4b#8, 0x59#8, 0x42#8, 0x45#8, 0x52#8, 0x2d#8, 0x31#8, 0x30#8,
   0x32#8, 0x34#8]
@[expose] def whisperRatchetBytes : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x52#8, 0x61#8, 0x74#8, 0x63#8,
   0x68#8, 0x65#8, 0x74#8]
@[expose] def whisperMsgKeysBytes : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8,
   0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8]

theorem pqxdhLabelBytes_eq :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = pqxdhLabelBytes := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel
theorem whisperRatchetBytes_eq :
    ofByteArray "WhisperRatchet".toUTF8 = whisperRatchetBytes := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel
theorem whisperMsgKeysBytes_eq :
    ofByteArray "WhisperMessageKeys".toUTF8 = whisperMsgKeysBytes := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel

/-- DAG-shared, zero-NTT `Val` builder for `o.keys` (`aliceAgreement` with `opk = none`). -/
@[expose] def vHandshakeKeys (baseTag : Nat) (ikA ikB spkB pqpk ekSk ent : Val)
    (ssBytes : HwBytes) (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat) : Val × Val × Val :=
  let dh1 := vAgreeDhPk dh1Tag ikAPkTag spkBPkTag ikA spkB
  let dh2 := vAgreeDhPk (baseTag + 0) ekPkTag ikBPkTag ekSk ikB
  let dh3 := vAgreeDhPk (baseTag + 1) ekPkTag spkBPkTag ekSk spkB
  let ss := vKemEncapSndKnown (baseTag + 2) pqpk ent ssBytes
  let ikm := vConcat (vLit ff32Bytes) (vConcat dh1 (vConcat dh2 (vConcat dh3 ss)))
  let prk := vDedup (vKdf (baseTag + 3) (vLit zeroSaltBytes) ikm)
  let info := vLit pqxdhLabelBytes
  let b1 := vDedup (vKdf (baseTag + 4) prk (vConcat info (vLit [1#8])))
  let b2 := vDedup (vKdf (baseTag + 5) prk (vConcat b1 (vConcat info (vLit [2#8]))))
  let b3 := vDedup (vKdf (baseTag + 6) prk (vConcat b2 (vConcat info (vLit [3#8]))))
  (b1, b2, b3)

/-- Zero-X25519, zero-NTT, zero-HMAC `Val` builder for `o.keys` using pre-certified public keys,
DHs, and HKDF outputs. -/
@[expose] def vHandshakeKeysKnown (baseTag : Nat) (ikA ikB spkB pqpk ekSk ent : Val)
    (ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes)
    (c : HkCert)
    (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat) : Val × Val × Val :=
  let dh1 := vAgreeDhPkKnown dh1Tag ikAPkTag spkBPkTag ikA spkB ikAPkBs spkBPkBs dh1Bs
  let dh2 := vAgreeDhPkKnown (baseTag + 0) ekPkTag ikBPkTag ekSk ikB ekPkBs ikBPkBs dh2Bs
  let dh3 := vAgreeDhPkKnown (baseTag + 1) ekPkTag spkBPkTag ekSk spkB ekPkBs spkBPkBs dh3Bs
  let ss := vKemEncapSndKnown (baseTag + 2) pqpk ent ssBytes
  let ikm := vConcat (vLit ff32Bytes) (vConcat dh1 (vConcat dh2 (vConcat dh3 ss)))
  let prk := vDedup (vKdfKnown (baseTag + 3) (vLit zeroSaltBytes) ikm c.prk)
  let info := vLit pqxdhLabelBytes
  let b1 := vDedup (vKdfKnown (baseTag + 4) prk (vConcat info (vLit [1#8])) c.rk)
  let b2 := vDedup (vKdfKnown (baseTag + 5) prk (vConcat b1 (vConcat info (vLit [2#8]))) c.ck)
  let b3 := vDedup (vKdfKnown (baseTag + 6) prk (vConcat b2 (vConcat info (vLit [3#8]))) c.pqr)
  (b1, b2, b3)

def isKeysUnsampledFast (st : HwBytes) : Bool :=
  let D := CryptoVerification.LibsignalSpqrV1.spqrDeps
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast
    (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.mlkem768Bounded defaultKyberFuel)
  match CryptoVerification.LibsignalSpqrV1.decodeState D st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match CryptoVerification.LibsignalSpqrV1.States.from_pb
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi
            Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast) pb with
      | .ok (.keysUnsampled _) => true
      | _ => false
    | none => false
  | .error _ => false

def isNonSamplingSendFast (st : HwBytes) : Bool :=
  let D := CryptoVerification.LibsignalSpqrV1.spqrDeps
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast
    (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.mlkem768Bounded defaultKyberFuel)
  match CryptoVerification.LibsignalSpqrV1.decodeState D st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match CryptoVerification.LibsignalSpqrV1.States.from_pb
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi
            Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast) pb with
      | .ok (.keysSampled _) | .ok (.headerSent _) => true
      | _ => false
    | none => false
  | .error _ => false

theorem spqrSend_short_coins_of_isKeysUnsampled {st coins : HwBytes}
    (hku : isKeysUnsampledFast st = true) (hlt : coins.length < 64) :
    spqrSendFuelOk defaultKyberFuel st coins = true ∧
    spqrSendMsgFast defaultKyberFuel st coins = [] := by
  unfold isKeysUnsampledFast at hku
  dsimp only at hku
  refine ⟨?_, ?_⟩
  · unfold spqrSendFuelOk Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFuelOkWith
    dsimp only
    cases hd : CryptoVerification.LibsignalSpqrV1.decodeState _ st with
    | error _ => rfl
    | ok statePb =>
      rw [hd] at hku; dsimp only at hku ⊢
      cases hi : statePb.inner with
      | none => rfl
      | some pb =>
        rw [hi] at hku; dsimp only at hku ⊢
        cases hs : CryptoVerification.LibsignalSpqrV1.States.from_pb _ _ pb with
        | error err => cases err <;> rfl
        | ok st0 =>
          rw [hs] at hku
          cases st0 <;> try (dsimp only at hku; cases hku)
          change (decide (coins.length < 64) || _) = true
          rw [decide_eq_true hlt]; rfl
  · unfold spqrSendMsgFast Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFast
      Symbolic.Swarm.SHARED.SpqrBytes.spqrSendB Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac
    rw [Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
    unfold CryptoVerification.LibsignalSpqrV1.toSpqrModel CryptoVerification.LibsignalSpqrV1.send
    dsimp only
    cases hd : CryptoVerification.LibsignalSpqrV1.decodeState _ st with
    | error _ => rfl
    | ok statePb =>
      rw [hd] at hku; dsimp only at hku ⊢
      cases hi : statePb.inner with
      | none => rw [hi] at hku; cases hku
      | some pb =>
        rw [hi] at hku
        dsimp only [CryptoVerification.LibsignalSpqrV1.spqrDeps] at hku ⊢
        cases hs : CryptoVerification.LibsignalSpqrV1.States.from_pb _ _ pb with
        | error err => cases err <;> rfl
        | ok st0 =>
          rw [hs] at hku
          cases st0 <;> try (dsimp only at hku; cases hku)
          rename_i s0
          dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
          unfold CryptoVerification.LibsignalSpqrV1.States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
            CryptoVerification.LibsignalSpqrV1.generate
            CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE
            CryptoVerification.LibsignalSpqrV1.bytesToVector?
          have hne64 : (coins.take 64).length ≠ 64 := by rw [List.length_take]; omega
          simp only [hne64, ↓reduceDIte]
          rfl

theorem spqrSend_const_of_isNonSampling {st : HwBytes} (hns : isNonSamplingSendFast st = true)
    (coins : HwBytes) :
    spqrSendFuelOk defaultKyberFuel st coins = true ∧
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFast defaultKyberFuel st coins =
      Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFast defaultKyberFuel st [] := by
  unfold isNonSamplingSendFast at hns
  dsimp only at hns
  refine ⟨?_, ?_⟩
  · unfold spqrSendFuelOk Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFuelOkWith
    dsimp only
    cases hd : CryptoVerification.LibsignalSpqrV1.decodeState _ st with
    | error _ => rfl
    | ok statePb =>
      rw [hd] at hns; dsimp only at hns ⊢
      cases hi : statePb.inner with
      | none => rfl
      | some pb =>
        rw [hi] at hns; dsimp only at hns ⊢
        cases hs : CryptoVerification.LibsignalSpqrV1.States.from_pb _ _ pb with
        | error err => cases err <;> rfl
        | ok st0 =>
          rw [hs] at hns
          cases st0 <;> try (dsimp only at hns; cases hns) <;> rfl
  · suffices (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast
          (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.mlkem768Bounded defaultKyberFuel))
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast)
        st coins).1 =
      (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast
          (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.mlkem768Bounded defaultKyberFuel))
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sha256CompressFast)
        st []).1 by
      unfold Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFast
        Symbolic.Swarm.SHARED.SpqrBytes.spqrSendB Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac
      rw [Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
      unfold CryptoVerification.LibsignalSpqrV1.toSpqrModel
      dsimp only
      rw [this]
    unfold CryptoVerification.LibsignalSpqrV1.send
    cases hd : CryptoVerification.LibsignalSpqrV1.decodeState _ st with
    | error _ => rfl
    | ok statePb =>
      rw [hd] at hns; dsimp only at hns ⊢
      cases hi : statePb.inner with
      | none => rfl
      | some pb =>
        rw [hi] at hns
        dsimp only [CryptoVerification.LibsignalSpqrV1.spqrDeps] at hns ⊢
        cases hs : CryptoVerification.LibsignalSpqrV1.States.from_pb _ _ pb with
        | error err => cases err <;> rfl
        | ok st0 =>
          rw [hs] at hns
          cases st0 <;> try (dsimp only at hns; cases hns)
          · rename_i s0
            dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult,
              CryptoVerification.LibsignalSpqrV1.States.send]
            rcases s0.send_hdr_chunk with _ | ⟨s', ch⟩ <;> rfl
          · rename_i s0
            dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult,
              CryptoVerification.LibsignalSpqrV1.States.send]
            rcases s0.send_ek_chunk with _ | ⟨s', ch⟩ <;> rfl

theorem st0Cert_s1_isKeysUnsampled : isKeysUnsampledFast st0Cert_s1 = true := by decide +kernel
theorem st0Cert_s2_isKeysUnsampled : isKeysUnsampledFast st0Cert_s2 = true := by decide +kernel
theorem st1Cert_s1_isNonSampling : isNonSamplingSendFast st1Cert_s1 = true := by decide +kernel

theorem rng36Fast_len : rng36Fast.length = 64 := by decide +kernel
theorem rng79Fast_len : rng79Fast.length = 64 := by decide +kernel
theorem cliCoins2Fast_len : cliCoins2Fast.length = 64 := by decide +kernel

theorem pin_coins_of_pqMsg_ne_nil {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st0 : DY.Bytes} {ts cl : Nat} {st0Bs rngBs : HwBytes}
    (hSpqr : RealSpqrSemantics S)
    (hst0 : gamma i S g st0 = st0Bs)
    (hrng_len : rngBs.length = 64)
    (hku : isKeysUnsampledFast st0Bs = true)
    (hcoins : cl = 0 ∨ (cl ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ rngBs.length ∧
      gamma i S g (randTerm ts cl) = rngBs.take n))
    (hpq_ne : gamma i S g (DY.Spqr.spqrSend st0 (randTerm ts cl)).2.2 ≠ []) :
    cl ≠ 0 ∧ gamma i S g (randTerm ts cl) = rngBs := by
  have hnot_lt : ∀ k : Nat, k < 64 → gamma i S g (randTerm ts cl) ≠ rngBs.take k := by
    intro k hk hγc
    have hlt_take : (rngBs.take k).length < 64 := by rw [List.length_take]; omega
    obtain ⟨hok0, hmsg0⟩ := spqrSend_short_coins_of_isKeysUnsampled hku hlt_take
    have hok : spqrSendFuelOk defaultKyberFuel (gamma i S g st0)
        (gamma i S g (randTerm ts cl)) = true := by
      rw [hst0, hγc]; exact hok0
    have hsm := gamma'_spqrSendMsg_real i g hSpqr hok
    have hγm : gamma i S g (DY.Spqr.spqrSend st0 (randTerm ts cl)).2.2 =
        spqrSendMsgFast defaultKyberFuel st0Bs (rngBs.take k) := by
      unfold DY.Spqr.spqrSend gamma
      dsimp only
      rw [hsm]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
      rw [← gamma, ← gamma, hst0, hγc]
    exact hpq_ne (hγm.trans hmsg0)
  rcases hcoins with rfl | ⟨hcl, n, _, hn_le, hγc⟩
  · exfalso
    have h0 : gamma i S g (randTerm ts 0) = rngBs.take 0 := by
      unfold gamma; rw [gamma'_randTerm_zero]; rfl
    exact hnot_lt 0 (by decide) h0
  · by_cases hlt : n < 64
    · exact False.elim (hnot_lt n hlt hγc)
    · have hn64 : n = 64 := by omega
      subst hn64
      exact ⟨hcl, hγc.trans (List.take_of_length_le (by omega))⟩

theorem spqrRecv_fst_eq {st msg : DY.Bytes} {idx : UInt32} {st' : DY.Bytes}
    (h : (DY.Spqr.spqrRecv st msg idx).map Prod.fst = some st') :
    st' = ({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
  unfold DY.Spqr.spqrRecv at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · simp only [Option.map_some, Option.some.injEq] at h; exact h.symm
      · cases h
    · simp only [Option.map_some, Option.some.injEq] at h; exact h.symm

@[expose] def coins2ExtraCands (tag : Nat) : List CandEntry :=
  (List.range 64).map fun k =>
    { shapeTag := tag, ai := true, isPt := false, bytes := cliCoins2Fast.take (k + 1) }

theorem call2_spqr_pins {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {st1V : Val} {st1 : DY.Bytes} {ts cl₂ tag : Nat}
    (hSpqr : RealSpqrSemantics S)
    (hst1 : ValCovers i S g pts shapeFn st1V st1)
    (hst1_bs : st1V.1 = st1Cert_s1)
    (hsh : tag ≠ 0 → randTerm ts cl₂ = shapeFn tag)
    (hcoins₂ : cl₂ = 0 ∨ (cl₂ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ cliCoins2Fast.length ∧
      gamma i S g (randTerm ts cl₂) = cliCoins2Fast.take n)) :
    ValCovers i S g pts shapeFn
      (st2Cert_s1, st1V.2 ++ coins2ExtraCands tag)
      (DY.Spqr.spqrSend st1 (randTerm ts cl₂)).1 ∧
    ValCovers i S g pts shapeFn
      (spqrKeyBytes salt2RawCert_s1, st1V.2 ++ coins2ExtraCands tag)
      (({ st := st1, coins := randTerm ts cl₂ } : DY.Spqr.SendKey.SubF DY.Bytes).pack) ∧
    ValCovers i S g pts shapeFn
      (pqMsg2Cert_s1, st1V.2 ++ coins2ExtraCands tag)
      (DY.Spqr.spqrSend st1 (randTerm ts cl₂)).2.2 := by
  have hst1_γ : gamma i S g st1 = st1Cert_s1 := hst1.1.trans hst1_bs
  let cBs := gamma i S g (randTerm ts cl₂)
  obtain ⟨hok0, hfast_eq⟩ := spqrSend_const_of_isNonSampling st1Cert_s1_isNonSampling cBs
  have hst2 : spqrSendStateFast defaultKyberFuel st1Cert_s1 cBs = st2Cert_s1 := by
    unfold spqrSendStateFast; rw [hfast_eq]; exact send2_s1_state
  have hkey2 : spqrSendKeyFast defaultKyberFuel st1Cert_s1 cBs = salt2RawCert_s1 := by
    unfold spqrSendKeyFast; rw [hfast_eq]; exact send2_s1_key
  have hmsg2 : spqrSendMsgFast defaultKyberFuel st1Cert_s1 cBs = pqMsg2Cert_s1 := by
    unfold spqrSendMsgFast; rw [hfast_eq]; exact send2_s1_msg
  have hok : spqrSendFuelOk defaultKyberFuel (gamma i S g st1)
      (gamma i S g (randTerm ts cl₂)) = true := by
    rw [hst1_γ]; exact hok0
  have hcov_c : ListCovers pts shapeFn (coins2ExtraCands tag)
      (gamma' i S g (randTerm ts cl₂)).memo := by
    rcases hcoins₂ with rfl | ⟨hcl, n, hn_pos, hn_le, hγn⟩
    · rw [gamma'_randTerm_zero]; exact listCovers_nil _ _ _
    · rw [cliCoins2Fast_len] at hn_le
      rw [gamma'_randTerm_nz i S g hcl]
      simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil]
      have hσ : g.σ ts cl₂ = cliCoins2Fast.take n := by
        rw [← gamma_randTerm_nz i S g hcl, hγn]
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      refine ⟨{ shapeTag := tag, ai := true, isPt := false, bytes := cliCoins2Fast.take n }, ?_,
        ⟨hσ.symm, fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩⟩
      unfold coins2ExtraCands
      refine List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hn_pos]
  have hss := gamma'_spqrSendState_real i g hSpqr hok
  have hsk := gamma'_spqrSendKey_real i g hSpqr hok
  have hsm := gamma'_spqrSendMsg_real i g hSpqr hok
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold DY.Spqr.spqrSend gamma; dsimp only
    rw [hss]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hst1_γ]; exact hst2
  · unfold DY.Spqr.spqrSend; dsimp only
    rw [hss]; simpa [opaqueNode] using listCovers_append hst1.2 hcov_c
  · unfold gamma; rw [hsk]; dsimp only [spqrKeyNode, opaqueNode]
    rw [← gamma, ← gamma, hst1_γ, hkey2]
  · rw [hsk]; simpa [spqrKeyNode, opaqueNode] using listCovers_append hst1.2 hcov_c
  · unfold DY.Spqr.spqrSend gamma; dsimp only
    rw [hsm]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hst1_γ]; exact hmsg2
  · unfold DY.Spqr.spqrSend; dsimp only
    rw [hsm]; simpa [opaqueNode] using listCovers_append hst1.2 hcov_c

/-! ## 6. `bobKeys` & `symDec` Reductions at Split 40 and Split 81 -/

theorem symDec_symEnc_toList_sub (k iv k' iv' m : DY.Bytes) :
    (DY.SymEnc.symDec k iv (DY.SymEnc.symEnc k' iv' m)).toList ⊆ [m] := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec, DY.SymEnc.symEnc,
    DY.SymEnc.CanSymEnc.symEnc]
  rw [DY.BytesView.view_pack]
  dsimp only
  split_ifs <;> simp

theorem bobKeys_iniAliceOut_eq {r : ProtocolSetup} {p : PreKeyFields} {tr : ExecTrace}
    {msgTerm : DY.Bytes}
    (hNe : r.alice ≠ r.bob) (hp_none : p.preKeyId = none) :
    let o := iniAliceOut tr (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    bobKeys r p ⟨o.ek, o.ct, msgTerm⟩ = some o.keys := by
  dsimp only
  unfold bobKeys iniAliceOut aliceAgreement
  rw [hp_none]
  dsimp only [Bind.bind, Pure.pure, Option.bind, Option.map]
  have hp0 : setupPublic r 0 = DY.DiffieHellman.dhPk (randTerm 0 32) :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe
  have hp2 : setupPublic r 2 = DY.DiffieHellman.dhPk (randTerm 5 32) :=
    CompMemoInjGt.setupPublic_2 hNe
  have hp4 : setupPublic r 4 = DY.DiffieHellman.dhPk (randTerm 10 32) :=
    CompMemoInjGt.setupPublic_4 hNe
  have hp6 : setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64) :=
    CompMemoInjGt.setupPublic_6 hNe
  have hs0 : setupSecret r 0 = randTerm 0 32 := CompMemoInjGt.setupSecret_0 hNe
  have hs1 : setupSecret r 1 = randTerm 5 32 := CompMemoInjGt.setupSecret_1 hNe
  have hs2 : setupSecret r 2 = randTerm 10 32 := CompMemoInjGt.setupSecret_2 hNe
  have hs4 : setupSecret r 4 = randTerm 16 64 := CompMemoInjGt.setupSecret_4 hNe
  rw [hp0, hp2, hp4, hp6, hs0, hs1, hs2, hs4]
  rw [CompExcuse.kemDecap_kemEncap_fst]
  dsimp only [errToOption, Option.getD]
  rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (randTerm 0 32) (randTerm 10 32),
      Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (randTerm tr.length 32) (randTerm 5 32),
      Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (randTerm tr.length 32) (randTerm 10 32)]

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
