/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanB
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertC1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertC2
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import BugInjection.Proofs.Spec.RealPrims.NoCollision

/-!
# Real-Primitive Clean-State Replay & Collision Refutation (`ev3`, `ev4`, `ev5`)

Proves `¬ NextEventCollides` on `ev3`, `ev4`, and `ev5` (and hence
`¬ CollisionAfterExplainedPrefix interp r S trace`) under `CliSetupMatchesRealPinned setup iw r` and
`RealSpqrMatch S` (`RealSpqrSemantics S`), fixing `cl1 = 64` and `cl2 = 64` and evaluating all
cryptographic and SPQR V1 operations via `Symbolic.BugInjection.Proofs.RealPrims.NoCollision`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion spqrA2B spqrB2A lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac createChain)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_literalToBytes
   gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real
   gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real gamma_trunc8
   hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast interp_x25519Pub_real
   x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel kyber1024DecapsBounded kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvKey_real
   gamma'_spqrRecvState_real gamma'_spqrSendKey_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrRecvFuelOk
   spqrRecvKeyFast spqrRecvStateFast spqrSendFast spqrSendFuelOk spqrSendKeyFast
   spqrSendMsgFast spqrSendStateFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered assumedInjective_concat assumedInjective_lit assumedInjective_trWireMsg
   candPairSafe candPairSafe_sound computeTrMacFast gamma_computeMac_trMsgKeys_real
   gamma_hkdfBlock1_real gamma_hkdfBlock2_real gamma_hkdfBlock3_real gamma_litByte_eq
   gamma_literalToBytes_eq noCandCollisionHsBool not_kyberMismatchOn_of_kemEncap_bounded
   not_stepReadsCollisionOn_bobStart_real whisperMessageKeysBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq
   trieBucket trieInsert withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Tests.Shared.Composed.Runs (Runs)
open Symbolic.Swarm.CREF

/-! ## 1. `FitsPins` and Interpretation-Generic `gClean` Setup / Draw Lemmas -/

public section

theorem fitsPins_of_realPinned {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r) : FitsPins r := by
  rcases hf with ⟨⟨hsm, _, _⟩, ⟨hs3, hs4, hs5⟩, ⟨ha, hb⟩⟩
  rcases hsm with
    ⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec, _, _, _⟩
  exact ⟨hwf, ha, hb, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hs3, hs4, hs5,
    hsig1, hpub, hsig2, hksec, compI0_kyberCorrectOn r setup.kyberCts⟩

end

private theorem gamma'_rand_lt22_real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' interp S (gClean g) (randTerm t n) = gamma' interp S g (randTerm t n) := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom (gClean g)) (concretizeAll interp S (gClean g)),
      DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  dsimp only [concretizeRandom]
  split
  · rfl
  · rw [gClean_σ_lt22 g ht]

private theorem gamma'_lit_eq_gClean_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ba : ByteArray) :
    gamma' interp S (gClean g) (DY.Literal.literalToBytes ba) =
      gamma' interp S g (DY.Literal.literalToBytes ba) :=
  (DY.Bytes.rec_eq concretizeLit (concretizeAll interp S (gClean g)) { lit := ba }).trans
    (DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g) { lit := ba }).symm

private theorem gamma'_dhPk_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {s : DY.Bytes}
    (hs : gamma' interp S g₁ s = gamma' interp S g₂ s) :
    gamma' interp S g₁ (DY.DiffieHellman.dhPk s) =
      gamma' interp S g₂ (DY.DiffieHellman.dhPk s) := by
  unfold gamma' at hs ⊢
  rw [show DY.DiffieHellman.dhPk s = ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack
        from rfl,
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g₂)]
  dsimp only [concretizeDhPk]
  rw [hs]

private theorem gamma'_kemPk_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {s : DY.Bytes}
    (hs : gamma' interp S g₁ s = gamma' interp S g₂ s) :
    gamma' interp S g₁ (DY.PQKem.kemPk s) = gamma' interp S g₂ (DY.PQKem.kemPk s) := by
  rw [gamma'_kemPk, gamma'_kemPk, hs]

private theorem gamma'_concat_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {a b : DY.Bytes}
    (ha : gamma' interp S g₁ a = gamma' interp S g₂ a)
    (hb : gamma' interp S g₁ b = gamma' interp S g₂ b) :
    gamma' interp S g₁ (DY.Concat.concat a b) = gamma' interp S g₂ (DY.Concat.concat a b) := by
  rw [gamma'_concat, gamma'_concat, ha, hb]

private theorem gamma'_sign_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {sk n m : DY.Bytes}
    (hsk : gamma' interp S g₁ sk = gamma' interp S g₂ sk)
    (hn : gamma' interp S g₁ n = gamma' interp S g₂ n)
    (hm : gamma' interp S g₁ m = gamma' interp S g₂ m) :
    gamma' interp S g₁ (DY.Signature.sign sk n m) =
      gamma' interp S g₂ (DY.Signature.sign sk n m) := by
  unfold gamma' at hsk hn hm ⊢
  rw [show DY.Signature.sign sk n m =
        ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g₂)]
  dsimp only [concretizeSign]
  rw [hsk, hn, hm]

private theorem ghostAndSemMatchSetup_gClean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hc : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean g) := by
  refine ⟨?_, ?_, hc.2.2⟩
  · intro p hp_mem
    have hp_r0 : p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
      rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at hp_mem
    have hlt : p.1 < 22 := by
      rcases List.mem_cons.mp hp_r0 with rfl | h1
      · decide
      · rcases List.mem_cons.mp h1 with rfl | h2
        · decide
        · rcases List.mem_cons.mp h2 with rfl | h3
          · decide
          · rcases List.mem_cons.mp h3 with rfl | h4
            · decide
            · rcases List.mem_cons.mp h4 with rfl | h5
              · decide
              · rcases List.mem_singleton.mp h5 with rfl; decide
    rw [gClean_σ_lt22 g hlt]
    exact hc.1 p hp_mem
  · intro t ht
    have h1 := hc.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    suffices hEq : gamma' interp S (gClean g) t = gamma' interp S g t by
      unfold gamma at h1 ⊢; rw [hEq]; exact h1
    rcases ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm
      rw [setupPublic_eq_of_fits hp 5, setupPublic_r0_5]
      exact gamma'_sign_eq_of_eq_real interp S (gClean g) g
        (gamma'_rand_lt22_real interp S g (by decide))
        (gamma'_rand_lt22_real interp S g (by decide))
        (gamma'_concat_eq_of_eq_real interp S (gClean g) g
          (gamma'_lit_eq_gClean_real interp S g _)
          (gamma'_dhPk_eq_of_eq_real interp S (gClean g) g
            (gamma'_rand_lt22_real interp S g (by decide))))
    · unfold ProtocolSetup.pqpkPubTerm
      rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
      exact gamma'_kemPk_eq_of_eq_real interp S (gClean g) g
        (gamma'_rand_lt22_real interp S g (by decide))
    · unfold ProtocolSetup.pqpkSigTerm
      rw [setupPublic_eq_of_fits hp 7, setupPublic_r0_7]
      exact gamma'_sign_eq_of_eq_real interp S (gClean g) g
        (gamma'_rand_lt22_real interp S g (by decide))
        (gamma'_rand_lt22_real interp S g (by decide))
        (gamma'_concat_eq_of_eq_real interp S (gClean g) g
          (gamma'_lit_eq_gClean_real interp S g _)
          (gamma'_kemPk_eq_of_eq_real interp S (gClean g) g
            (gamma'_rand_lt22_real interp S g (by decide))))

private theorem spkSig_pqpk_gamma_of_fits_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hc : GhostAndSemMatchSetup interp r S g) :
    gamma interp S (gClean g) (setupPublic r0 5) = setup.spkSig ∧
    gamma interp S (gClean g) pqpkBClean = setup.kyberPk ∧
    gamma interp S (gClean g) (setupPublic r0 7) = setup.kyberPkSig := by
  have hc' := ghostAndSemMatchSetup_gClean_real hp hc
  have h5 := hc'.2.1 r.spkSigTerm (by simp)
  unfold ProtocolSetup.spkSigTerm at h5
  rw [hp.hspkSig, setupPublic_eq_of_fits hp 5] at h5
  have h6 := hc'.2.1 r.pqpkPubTerm (by simp)
  unfold ProtocolSetup.pqpkPubTerm at h6
  rw [hp.hpqpkPub, setupPublic_eq_of_fits hp 6, setupPublic_r0_6] at h6
  have h7 := hc'.2.1 r.pqpkSigTerm (by simp)
  unfold ProtocolSetup.pqpkSigTerm at h7
  rw [hp.hpqpkSig, setupPublic_eq_of_fits hp 7] at h7
  exact ⟨h5, h6, h7⟩

private theorem drawsMatch_s0Clean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean g)
      (rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++
          [{ rngEntry (randTerm 24 32) with anchor := some 27 }]))
      ev0.coins := by
  let kcPieces : List HwBytes :=
    (List.range 32).map fun j => (ev0CoinsLit.drop (32 + 4 * j)).take 4
  refine ⟨[dagBytes 67] ++ kcPieces ++ [dagBytes 72], ?_, ?_, ?_⟩
  · intro p hp
    have hne_all : ∀ q ∈ ([dagBytes 67] ++ kcPieces ++ [dagBytes 72] : List HwBytes), q ≠ [] := by
      decide +kernel
    exact hne_all p hp
  · rw [ev0_coins_eq_lit]
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    decide +kernel
  · simp only [List.singleton_append]
    refine List.Forall₂.cons ?_ ?_
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
      rfl
    · have hkc : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean g) .rng p v)
          kcPieces (kyberCoinEntries (randTerm 23 32)) := by
        unfold kcPieces kyberCoinEntries
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun j hj => ?_
        refine ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
        · have hlen_all :
              ∀ k ∈ List.range 32, ((ev0CoinsLit.drop (32 + 4 * k)).take 4).length = 4 := by
            decide +kernel
          exact hlen_all j hj
        · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
          change (dagBytes 69).length = 32; decide +kernel
        · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
          change ((ev0CoinsLit.drop (32 + 4 * j)).take 4).head? = (dagBytes 69)[j]?
          have hhd_all : ∀ k ∈ List.range 32,
              ((ev0CoinsLit.drop (32 + 4 * k)).take 4).head? = (dagBytes 69)[k]? := by
            decide +kernel
          exact hhd_all j hj
      have hdhs : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean g) .rng p v)
          [dagBytes 72] [{ rngEntry (randTerm 24 32) with anchor := some 27 }] := by
        refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
        simp only [rngEntry, List.map_cons, List.map_nil]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
        rfl
      exact forall2_append_loc hkc hdhs

private theorem drawsMatch_s1Clean_64_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean g)
      (([(randTerm 32 64, 64)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)
      ev1.coins := by
  simp only [List.filter_cons, List.filter_nil, show ((64 : Nat) != 0) = true by decide,
    ↓reduceIte, List.map_cons, List.map_nil]
  refine ⟨[ev1.coins.take 64], ?_, ⟨ev1.coins.drop 64, by simp [List.take_append_drop]⟩,
    List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  · intro p hp; rcases List.mem_singleton.mp hp with rfl; decide +kernel
  · simp only [rngEntry, List.map_cons, List.map_nil]
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
    rfl

private theorem drawsMatch_s2Clean_64_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean g)
      (([(randTerm 39 64, 64)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)
      ev2.coins := by
  simp only [List.filter_cons, List.filter_nil, show ((64 : Nat) != 0) = true by decide,
    ↓reduceIte, List.map_cons, List.map_nil]
  refine ⟨[ev2.coins.take 64], ?_, ⟨ev2.coins.drop 64, by simp [List.take_append_drop]⟩,
    List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  · intro p hp; rcases List.mem_singleton.mp hp with rfl; decide +kernel
  · simp only [rngEntry, List.map_cons, List.map_nil]
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
    rfl

/-! ## 2. Real-Primitive `SafeEntryReal` / `SafeMemoReal` & `TRState` Comparse Coverage -/

@[expose] public def SafeEntryReal (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (master : List CandEntry)
    (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧ (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ c ∈ master, EntryCovered pts shapeFn c x)

@[expose] public def SafeMemoReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (master : List CandEntry)
    (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g b).memo, SafeEntryReal pts shapeFn master x

@[expose] public def masterCandOk (master : List CandEntry) : Bool :=
  withForcedList master [] fun ms =>
  (ms.all fun c => !c.ai || c.isPt || decide (8 ≤ c.bytes.length)) &&
  noCandCollisionHsBool ms ms [[0x01#8, 0x00#8]]

private theorem not_memoCollisionOn_of_safeMemoReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hok : masterCandOk master = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold masterCandOk noCandCollisionHsBool at hok
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hLen8All, hAnchorAll, hPairsAll⟩ := hok
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : SafeEntryReal pts shapeFn master x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntryReal pts shapeFn master x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  have hAi8 : ∀ {c : CandEntry}, c ∈ master → c.ai = true → c.isPt = false →
      8 ≤ c.bytes.length := by
    intro c hc hai hptf
    have h := List.all_eq_true.mp hLen8All c hc
    simp [hai, hptf] at h
    exact h
  have hNo0100 : ∀ {c : CandEntry}, c ∈ master → c.ai = true →
      ¬ ([0x01#8, 0x00#8] <:+ c.bytes) := by
    intro c hc hai ⟨pfx, heq⟩
    have h := List.all_eq_true.mp hAnchorAll c hc
    simp only [hai, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true] at h
    have h2 : 2 ≤ c.bytes.length := by rw [← heq, List.length_append]; simp
    have hd : c.bytes.drop (c.bytes.length - 2) = [0x01#8, 0x00#8] := by
      rw [← heq]
      have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
        rw [List.length_append]; simp
      rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
        List.nil_append, Nat.sub_self, List.drop_zero]
    simp [h2, hd] at h
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨c₁, hc₁_mem, hc₁_cov⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨c₂, hc₂_mem, hc₂_cov⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have hai₂ := hc₂_cov.2.1 (hpt₁ hm₁).2.1
      cases hpt_c₂ : c₂.isPt
      · have h8 := hAi8 hc₂_mem hai₂ hpt_c₂
        rw [hc₂_cov.1, ← hbytes] at h8; omega
      · exact (hpt₁ hm₁).1 (hc₂_cov.2.2.2 hpt_c₂)
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨c₂, hc₂_mem, hc₂_cov⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h <;> simp_all
    · have hai₂ : c₂.ai = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hc₂_cov.2.1 h
      cases hpt_c₂ : c₂.isPt
      · rcases hni₁ with hlt₁ | hsfx₁
        · have h8 := hAi8 hc₂_mem hai₂ hpt_c₂
          rw [hc₂_cov.1, ← hbytes] at h8; omega
        · rw [hbytes, ← hc₂_cov.1] at hsfx₁
          exact hNo0100 hc₂_mem hai₂ hsfx₁
      · have := (hpt₂ (hc₂_cov.2.2.2 hpt_c₂)).2.1
        rw [hnai₁] at this; cases this
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨c₂, hc₂_mem, hc₂_cov⟩
    · have hai₁ := hc₁_cov.2.1 (hpt₂ hm₂).2.1
      cases hpt_c₁ : c₁.isPt
      · have h8 := hAi8 hc₁_mem hai₁ hpt_c₁
        rw [hc₁_cov.1, hbytes] at h8; omega
      · exact (hpt₂ hm₂).1 (hc₁_cov.2.2.2 hpt_c₁)
    · have hai₁ : c₁.ai = true := by
        rcases hinj with h | h
        · exact hc₁_cov.2.1 h
        · rw [hnai₂] at h; cases h
      cases hpt_c₁ : c₁.isPt
      · rcases hni₂ with hlt₂ | hsfx₂
        · have h8 := hAi8 hc₁_mem hai₁ hpt_c₁
          rw [hc₁_cov.1, hbytes] at h8; omega
        · rw [← hbytes, ← hc₁_cov.1] at hsfx₂
          exact hNo0100 hc₁_mem hai₁ hsfx₂
      · have := (hpt₁ (hc₁_cov.2.2.2 hpt_c₁)).2.1
        rw [hnai₂] at this; cases this
    · have hb_eq : c₁.bytes = c₂.bytes := hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm)
      have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
      have hbuck : c₂ ∈ trieBucket
          ((master ++ master).foldl
            (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
          (firstTwoBytesKey c₁.bytes) := by
        rw [hkey]
        exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
          (Or.inl (List.mem_append_left _ hc₂_mem))
      have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hPairsAll c₁ hc₁_mem) c₂ hbuck
      exact candPairSafe_sound hc₁_cov hc₂_cov hsafe ⟨hsh, hinj, hpt₁, hpt₂, hbytes⟩

private theorem safeMemoReal_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} (h : ba.size < 8) :
    SafeMemoReal interp S g pts shapeFn master (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes] at hx
  dsimp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inl ⟨assumedInjective_lit ⟨ba⟩, Or.inl ?_⟩)
  change (DY.Libsignal.Composed.Refinement.ofByteArray ba).length < 8
  unfold DY.Libsignal.Composed.Refinement.ofByteArray
  rw [List.length_map, Array.length_toList]
  exact h

private theorem safeMemoReal_bool_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (b : Bool) :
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
    · exact safeMemoReal_lit_short (by rw [alice_utf8_size]; decide)
    · exact safeMemoReal_lit_short (by rw [bob_utf8_size]; decide)

private theorem safeMemoReal_uint32_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (x : UInt32) :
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
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hx ⊢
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
  | nil =>
    rw [concatPrefixes_nil]
    exact ⟨hs_sm, hs_sfx⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨htl_sm, pfx, htl_sfx⟩ := ih (fun u hu => hps u (List.mem_cons_of_mem _ hu))
    have hsfx : [0x01#8, 0x00#8] <:+
        gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) := by
      refine ⟨gamma interp S g p ++ pfx, ?_⟩
      rw [gamma_concat, List.append_assoc, htl_sfx]
    refine ⟨?_, hsfx⟩
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxp | hxtl
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2]; exact hsfx
    · exact hps p List.mem_cons_self x hxp
    · exact htl_sm x hxtl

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
      mid ++ [litByte 1, litByte 0] := by rw [hk_rIdx]; exact hr_eq0
  let s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  let s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]
    rw [gamma_concat, gamma_litByte_eq, hemp, gamma_literalToBytes_eq]
    decide +kernel
  have hs0_sm : SafeMemoReal interp S g pts shapeFn master s0 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2]; change (gamma interp S g s0).length < 8; rw [hs0_g]; decide
    · exact safeMemoReal_lit_short (ba := ⟨#[0]⟩) (by decide) x hxa
    · rw [hemp] at hxb
      exact safeMemoReal_lit_short (ba := ByteArray.empty) (by decide) x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]
    rw [gamma_concat, gamma_litByte_eq, hs0_g]
    decide +kernel
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : SafeMemoReal interp S g pts shapeFn master s1 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2]; exact hs1_sfx
    · exact safeMemoReal_lit_short (ba := ⟨#[1]⟩) (by decide) x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize
          c.index ++ mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, ← List.append_assoc, concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine safeMemoReal_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact safeMemoReal_uint32_serialize c.index u hu32
  · have hsn : u ∈
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize
          c.rIdx := by
      rw [hr_eq]
      exact List.mem_append_left _ hmid_u
    exact safeMemoReal_slowNat_serialize c.rIdx u hsn

private theorem safeMemoReal_trState_of_dr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain}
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
    unfold stateAnchorPair
    rw [hrecv_eq, hlast]
  obtain ⟨htail_sm, pfx_tail, htail_sfx⟩ :=
    safeMemoReal_recvTail (interp := interp) (S := S) (g := g) (pts := pts)
      (shapeFn := shapeFn) (master := master) hrIdx
  have hck_sm : SafeMemoReal interp S g pts shapeFn master cLast.chainKey :=
    (hrecv cLast (mem_of_getLast? hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm : SafeMemoReal interp S g pts shapeFn master u := by
      unfold trStateProxyRoots at hu
      rw [hanchor, hpart] at hu
      dsimp only at hu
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
  · rw [hanchor] at hsp
    dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

private theorem safeMemoReal_symDec {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {k iv ct pt : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some pt)
    (hct : SafeMemoReal interp S g pts shapeFn master ct) :
    SafeMemoReal interp S g pts shapeFn master pt := by
  rw [local_symDec_eq_some k iv ct pt hdec] at hct
  intro x hx
  apply hct x
  unfold gamma' at hx ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)]
  simp only [concretizeSym, DY.Libsignal.Composed.Refinement.node, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hx))

public theorem safeMemoReal_trialTerms {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal interp S g pts shapeFn master t)
    (hct : SafeMemoReal interp S g pts shapeFn master msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).cipherKey ∧
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).macKey ∧
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).iv ∧
      SafeMemoReal interp S g pts shapeFn master
        (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal interp S g pts shapeFn master t := by
  intro t ht
  unfold trialTerms at ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · exact hextra t ht
  · cases hs : ctx.seed? with
    | none => rw [hs] at ht; cases ht
    | some seed =>
      rw [hs, List.mem_flatMap] at ht
      rcases ht with ⟨salt, hsalt, ht⟩
      obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac_ok
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey
            (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht; simp only [Option.toList, List.mem_singleton] at ht; subst ht
          exact safeMemoReal_symDec hdec hct

/-! ## 3. Clean `TermTmpl` Definitions, `cleanShapeFn`, and Master Candidate Table (`cl1 = cl2 = 64`) -/

public abbrev cleanPts : List DY.Bytes := [randTerm 31 32, randTerm 38 32]

def pqxdhLabelBytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray
    "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8

def whisperRatchetBytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "WhisperRatchet".toUTF8

def aliceUtf8Bytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "alice".toUTF8

def bobUtf8Bytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "bob".toUTF8

private theorem pqxdhLabelBytes_eq_fast : pqxdhLabelBytes = pqxdhLblFast := by
  unfold pqxdhLabelBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel

private theorem whisperRatchetBytes_eq_fast : whisperRatchetBytes = wrLblFast := by
  unfold whisperRatchetBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel

private theorem whisperMessageKeysBytes_eq_fast : whisperMessageKeysBytes = wmkLblFast := by
  unfold whisperMessageKeysBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel

private theorem aliceUtf8Bytes_eq_fast : aliceUtf8Bytes = aliceUtf8Fast := by
  unfold aliceUtf8Bytes; rw [toUTF8_eq_utf8Encode]; decide +kernel

private theorem bobUtf8Bytes_eq_fast : bobUtf8Bytes = bobUtf8Fast := by
  unfold bobUtf8Bytes; rw [toUTF8_eq_utf8Encode]; decide +kernel

private theorem computeTrMacFast_eq_fast : computeTrMacFast = computeTrMacFast' := by
  funext s sd a b w
  unfold computeTrMacFast computeTrMacFast'
  rw [whisperMessageKeysBytes_eq_fast]

public abbrev mkAi (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := false, bytes := bs }

public abbrev mkPt (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := true, bytes := bs }

public abbrev mkNai (bs : HwBytes) : CandEntry :=
  { shapeTag := 0, ai := false, isPt := false, bytes := bs }

@[expose] public def bs_b0 : HwBytes := [0x00#8]
@[expose] public def bs_b1 : HwBytes := [0x01#8]
private def bs_b2 : HwBytes := [0x02#8]
private def bs_b3 : HwBytes := [0x03#8]
private def bs_b5 : HwBytes := [0x05#8]
@[expose] public def bs_disc : HwBytes := List.replicate 32 0xff#8
@[expose] public def bs_zero32 : HwBytes := List.replicate 32 0x00#8

@[expose] public def bs_ikASk : HwBytes := setup.aliceId
@[expose] public def bs_ikBSk : HwBytes := setup.bobId
@[expose] public def bs_spkBSk : HwBytes := setup.spk
@[expose] public def bs_pqskB : HwBytes := fillFresh 16 64
@[expose] public def bs_ekSk : HwBytes := dagBytes 67
@[expose] public def bs_kyberEnt : HwBytes := dagBytes 69
@[expose] public def bs_dhsASk : HwBytes := dagBytes 72
@[expose] public def bs_coins1 : HwBytes := ev1.coins.take 64
@[expose] public def bs_coins2 : HwBytes := ev2.coins.take 64
@[expose] public def bs_dhsBSk : HwBytes := dagBytes 127
@[expose] public def bs_pt1 : HwBytes := ev1.input
@[expose] public def bs_pt2 : HwBytes := ev2.input

private def bs_ikAPk : HwBytes := x25519PubBytesFast bs_ikASk
private def bs_ikBPk : HwBytes := x25519PubBytesFast bs_ikBSk
private def bs_spkBPk : HwBytes := x25519PubBytesFast bs_spkBSk
private def bs_ekPk : HwBytes := x25519PubBytesFast bs_ekSk
private def bs_dhsAPk : HwBytes := x25519PubBytesFast bs_dhsASk
private def bs_dhsBPk : HwBytes := x25519PubBytesFast bs_dhsBSk
private def bs_pqpkB : HwBytes := setup.kyberPk
public def bs_serIkA : HwBytes := bs_b5 ++ bs_ikAPk
public def bs_serIkB : HwBytes := bs_b5 ++ bs_ikBPk
@[expose] public def bs_kemCt : HwBytes := dagBytes 70
@[expose] public def bs_kemSs : HwBytes := dagBytes 71

private def bs_dh1 : HwBytes := x25519DhBytesFast bs_ikASk bs_spkBPk
private def bs_dh2 : HwBytes := x25519DhBytesFast bs_ekSk bs_ikBPk
private def bs_dh3 : HwBytes := x25519DhBytesFast bs_ekSk bs_spkBPk
private def bs_dhInit : HwBytes := x25519DhBytesFast bs_dhsASk bs_spkBPk
private def bs_dhBob : HwBytes := x25519DhBytesFast bs_dhsBSk bs_dhsAPk
private def bs_dhSelfA : HwBytes := x25519DhBytesFast bs_dhsASk bs_dhsAPk

private def bs_pqIkm3 : HwBytes := bs_dh3 ++ bs_kemSs
private def bs_pqIkm2 : HwBytes := bs_dh2 ++ bs_pqIkm3
private def bs_pqIkm1 : HwBytes := bs_dh1 ++ bs_pqIkm2
private def bs_pqIkm : HwBytes := bs_disc ++ bs_pqIkm1
private def bs_pqPrk : HwBytes := hmacSha256Fast bs_zero32 bs_pqIkm
private def bs_pq1 : HwBytes := pqxdhLabelBytes ++ bs_b1
public def bs_keysRk : HwBytes := hmacSha256Fast bs_pqPrk bs_pq1
private def bs_pq2 : HwBytes := pqxdhLabelBytes ++ bs_b2
private def bs_keysC2 : HwBytes := bs_keysRk ++ bs_pq2
public def bs_keysCk : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC2
private def bs_pq3 : HwBytes := pqxdhLabelBytes ++ bs_b3
private def bs_keysC3 : HwBytes := bs_keysCk ++ bs_pq3
public def bs_keysPqr : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC3

private def bs_wr1 : HwBytes := whisperRatchetBytes ++ bs_b1
private def bs_wr2 : HwBytes := whisperRatchetBytes ++ bs_b2
private def bs_stA0Prk : HwBytes := hmacSha256Fast bs_keysRk bs_dhInit
public def bs_stA0Rk : HwBytes := hmacSha256Fast bs_stA0Prk bs_wr1
private def bs_stA0C2 : HwBytes := bs_stA0Rk ++ bs_wr2
public def bs_stA0Cks : HwBytes := hmacSha256Fast bs_stA0Prk bs_stA0C2
public def bs_stA0Sid : HwBytes := bs_dhsAPk ++ bs_keysRk

public def bs_salt1 : HwBytes := dagBytes 21
private def bs_pqm1 : HwBytes := dagBytes 22
public def bs_salt2 : HwBytes := dagBytes 23
private def bs_pqm2 : HwBytes := dagBytes 24

public def bs_seed1 : HwBytes := hmacSha256Fast bs_stA0Cks bs_b1
public def bs_stA1Cks : HwBytes := hmacSha256Fast bs_stA0Cks bs_b2
public def bs_seed2 : HwBytes := hmacSha256Fast bs_stA1Cks bs_b1
public def bs_stA2Cks : HwBytes := hmacSha256Fast bs_stA1Cks bs_b2

private def bs_wmk1 : HwBytes := whisperMessageKeysBytes ++ bs_b1
private def bs_wmk2 : HwBytes := whisperMessageKeysBytes ++ bs_b2
private def bs_wmk3 : HwBytes := whisperMessageKeysBytes ++ bs_b3

private def trMsgKeysPrkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast bsSalt bsSeed

public def trMsgKeysCkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) bs_wmk1

public def trMsgKeysMkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2)

public def trMsgKeysIvBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3)

public def computeMacBs (bsMk bsA bsB bsW : HwBytes) : HwBytes :=
  (hmacSha256Fast bsMk (bsA ++ (bsB ++ bsW))).take 8

public def trialGroupCands (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes) :
    List CandEntry :=
  forceListBV8 (hmacSha256Fast bsSalt bsSeed) fun prk =>
  forceListBV8 (hmacSha256Fast prk bs_wmk1) fun ck =>
  let cc2 := ck ++ bs_wmk2
  forceListBV8 (hmacSha256Fast prk cc2) fun mk =>
  let cc3 := mk ++ bs_wmk3
  forceListBV8 (hmacSha256Fast prk cc3) fun iv =>
  let bw := bsB ++ bsW
  let abw := bsA ++ bw
  forceListBV8 (hmacSha256Fast mk abw) fun fmac =>
  let mac := fmac.take 8
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) mac,
   mkNai cc2, mkNai cc3, mkNai bw, mkNai abw]

private def bs_m1Ck : HwBytes := trMsgKeysCkBs bs_salt1 bs_seed1
private def bs_m1Mk : HwBytes := trMsgKeysMkBs bs_salt1 bs_seed1
private def bs_m1Iv : HwBytes := trMsgKeysIvBs bs_salt1 bs_seed1
private def bs_ct1 : HwBytes := aesCbcEncryptFast bs_m1Ck bs_m1Iv bs_pt1
@[expose] public def bs_wire1 : HwBytes := dagBytes 106
private def bs_mac1 : HwBytes := computeMacBs bs_m1Mk bs_serIkA bs_serIkB bs_wire1
private def bs_m1 : HwBytes := bs_wire1 ++ bs_mac1

private def bs_m2Ck : HwBytes := trMsgKeysCkBs bs_salt2 bs_seed2
private def bs_m2Mk : HwBytes := trMsgKeysMkBs bs_salt2 bs_seed2
private def bs_m2Iv : HwBytes := trMsgKeysIvBs bs_salt2 bs_seed2
private def bs_ct2 : HwBytes := aesCbcEncryptFast bs_m2Ck bs_m2Iv bs_pt2
@[expose] public def bs_wire2 : HwBytes := dagBytes 121
private def bs_mac2 : HwBytes := computeMacBs bs_m2Mk bs_serIkA bs_serIkB bs_wire2
private def bs_m2 : HwBytes := bs_wire2 ++ bs_mac2

private def bs_stBPrk : HwBytes := hmacSha256Fast bs_stA0Rk bs_dhBob
public def bs_rkB3 : HwBytes := hmacSha256Fast bs_stBPrk bs_wr1
private def bs_stBC2 : HwBytes := bs_rkB3 ++ bs_wr2
public def bs_cksB3 : HwBytes := hmacSha256Fast bs_stBPrk bs_stBC2

private def bs_selfAPrk : HwBytes := hmacSha256Fast bs_stA0Rk bs_dhSelfA
public def bs_selfARk : HwBytes := hmacSha256Fast bs_selfAPrk bs_wr1
private def bs_selfAC2 : HwBytes := bs_selfARk ++ bs_wr2
public def bs_selfACkr : HwBytes := hmacSha256Fast bs_selfAPrk bs_selfAC2
public def bs_selfASeed : HwBytes := hmacSha256Fast bs_selfACkr bs_b1
public def bs_selfACk1 : HwBytes := hmacSha256Fast bs_selfACkr bs_b2

public def bs_spqrA0 : HwBytes := spqrInitFast bs_keysPqr spqrA2BBytes
public def bs_spqrA1 : HwBytes := lit_spqrA1
public def bs_spqrA2 : HwBytes := spqrSendStateFast defaultKyberFuel bs_spqrA1 bs_coins2
public def bs_spqrB0 : HwBytes := spqrInitFast bs_keysPqr spqrB2ABytes
public def bs_spqrB3 : HwBytes := spqrRecvStateFast defaultKyberFuel bs_spqrB0 bs_pqm2
public def bs_spqrB4 : HwBytes := spqrRecvStateFast defaultKyberFuel bs_spqrB3 bs_pqm1

@[expose] public def concatPrefixesBs : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixesBs ps s

@[expose] public def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s => mkNai (p ++ concatPrefixesBs ps s) :: concatPrefixesCands ps s

private def secIkAPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Bytes, bs_b0, bs_b0]
private def secIkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b0, bs_b0]
private def secSpkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b0, bs_b1]
private def secPqskBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b1, bs_b0]

private def csLits : List CandEntry :=
  [mkNai bs_zero32, mkNai bs_disc, mkNai pqxdhLabelBytes, mkNai whisperRatchetBytes,
   mkNai whisperMessageKeysBytes, mkNai spqrA2BBytes, mkNai spqrB2ABytes,
   mkNai spqrIdx1Bytes, mkNai spqrIdx2Bytes,
   mkNai bs_pq1, mkNai bs_pq2, mkNai bs_pq3, mkNai bs_wr1, mkNai bs_wr2,
   mkNai bs_wmk1, mkNai bs_wmk2, mkNai bs_wmk3]

@[expose] public def csRands : List CandEntry :=
  [mkAi 1 bs_ikASk, mkAi 2 bs_ikBSk, mkAi 3 bs_spkBSk, mkAi 4 bs_pqskB,
   mkAi 5 bs_ekSk, mkAi 6 bs_kyberEnt, mkAi 7 bs_dhsASk,
   mkAi 8 bs_coins1, mkAi 9 bs_coins2, mkAi 10 bs_dhsBSk,
   mkPt 11 bs_pt1, mkPt 12 bs_pt2]

private def csPksAndKem : List CandEntry :=
  [mkAi 13 bs_ikAPk, mkAi 14 bs_ikBPk, mkAi 15 bs_spkBPk,
   mkAi 16 bs_ekPk, mkAi 17 bs_dhsAPk, mkAi 18 bs_dhsBPk,
   mkNai bs_serIkA, mkNai bs_serIkB,
   mkAi 19 bs_kemCt, mkAi 20 bs_kemSs,
   mkAi 21 bs_dh1, mkAi 22 bs_dh2, mkAi 23 bs_dh3,
   mkAi 24 bs_dhInit, mkAi 25 bs_dhBob, mkAi 26 bs_dhSelfA]

private def csPqxdhAndChains : List CandEntry :=
  [mkNai bs_pqIkm3, mkNai bs_pqIkm2, mkNai bs_pqIkm1, mkNai bs_pqIkm,
   mkAi 27 bs_pqPrk, mkAi 28 bs_keysRk, mkNai bs_keysC2, mkAi 29 bs_keysCk,
   mkNai bs_keysC3, mkAi 30 bs_keysPqr,
   mkAi 31 bs_stA0Prk, mkAi 32 bs_stA0Rk, mkNai bs_stA0C2, mkAi 33 bs_stA0Cks, mkNai bs_stA0Sid,
   mkAi 34 bs_seed1, mkAi 35 bs_stA1Cks,
   mkAi 40 bs_ct1, mkNai bs_wire1, mkNai bs_m1,
   mkAi 43 bs_seed2, mkAi 44 bs_stA2Cks,
   mkAi 49 bs_ct2, mkNai bs_wire2, mkNai bs_m2,
   mkAi 52 bs_stBPrk, mkAi 53 bs_rkB3, mkNai bs_stBC2, mkAi 54 bs_cksB3,
   mkAi 55 bs_selfAPrk, mkAi 56 bs_selfARk, mkNai bs_selfAC2, mkAi 57 bs_selfACkr,
   mkAi 58 bs_selfASeed, mkAi 59 bs_selfACk1]

private def csSecrets : List CandEntry :=
  concatPrefixesCands secIkAPrefixesBs bs_ikASk ++
  concatPrefixesCands secIkBPrefixesBs bs_ikBSk ++
  concatPrefixesCands secSpkBPrefixesBs bs_spkBSk ++
  concatPrefixesCands secPqskBPrefixesBs bs_pqskB

private def csTrials : List CandEntry :=
  trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 60 64 bs_zero32 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 66 70 bs_salt1 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 72 76 bs_zero32 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 78 82 bs_salt1 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 84 88 bs_salt2 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 90 94 bs_zero32 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 96 100 bs_salt2 bs_seed1 bs_serIkA bs_serIkB bs_wire1

public def cleanMasterCs : List CandEntry :=
  csLits ++ csRands ++ csPksAndKem ++ csPqxdhAndChains ++ csSecrets ++ csTrials

private theorem h_pq1 : bs_pq1 = pqxdhLblFast ++ [0x01#8] := by
  unfold bs_pq1 bs_b1; rw [pqxdhLabelBytes_eq_fast]
private theorem h_pq2 : bs_pq2 = pqxdhLblFast ++ [0x02#8] := by
  unfold bs_pq2 bs_b2; rw [pqxdhLabelBytes_eq_fast]
private theorem h_pq3 : bs_pq3 = pqxdhLblFast ++ [0x03#8] := by
  unfold bs_pq3 bs_b3; rw [pqxdhLabelBytes_eq_fast]
private theorem h_wr1 : bs_wr1 = wrLblFast ++ [0x01#8] := by
  unfold bs_wr1 bs_b1; rw [whisperRatchetBytes_eq_fast]
private theorem h_wr2 : bs_wr2 = wrLblFast ++ [0x02#8] := by
  unfold bs_wr2 bs_b2; rw [whisperRatchetBytes_eq_fast]
private theorem h_wmk1 : bs_wmk1 = wmkLblFast ++ [0x01#8] := by
  unfold bs_wmk1 bs_b1; rw [whisperMessageKeysBytes_eq_fast]
private theorem h_wmk2 : bs_wmk2 = wmkLblFast ++ [0x02#8] := by
  unfold bs_wmk2 bs_b2; rw [whisperMessageKeysBytes_eq_fast]
private theorem h_wmk3 : bs_wmk3 = wmkLblFast ++ [0x03#8] := by
  unfold bs_wmk3 bs_b3; rw [whisperMessageKeysBytes_eq_fast]

private theorem h_ikAPk : bs_ikAPk = lit_ikAPk := cert_ikAPk
private theorem h_ikBPk : bs_ikBPk = lit_ikBPk := cert_ikBPk
private theorem h_spkBPk : bs_spkBPk = lit_spkBPk := cert_spkBPk
private theorem h_ekPk : bs_ekPk = lit_ekPk := cert_ekPk
private theorem h_dhsAPk : bs_dhsAPk = lit_dhsAPk := cert_dhsAPk
private theorem h_dhsBPk : bs_dhsBPk = lit_dhsBPk := cert_dhsBPk
private theorem h_serIkA : bs_serIkA = [0x05#8] ++ lit_ikAPk := by
  unfold bs_serIkA bs_b5; rw [h_ikAPk]
private theorem h_serIkB : bs_serIkB = [0x05#8] ++ lit_ikBPk := by
  unfold bs_serIkB bs_b5; rw [h_ikBPk]
private theorem h_dh1 : bs_dh1 = lit_dh1 := by
  unfold bs_dh1 bs_ikASk; rw [h_spkBPk]; exact cert_dh1
private theorem h_dh2 : bs_dh2 = lit_dh2 := by
  unfold bs_dh2 bs_ekSk; rw [h_ikBPk]; exact cert_dh2
private theorem h_dh3 : bs_dh3 = lit_dh3 := by
  unfold bs_dh3 bs_ekSk; rw [h_spkBPk]; exact cert_dh3
private theorem h_dhInit : bs_dhInit = lit_dhInit := by
  unfold bs_dhInit bs_dhsASk; rw [h_spkBPk]; exact cert_dhInit
private theorem h_dhBob : bs_dhBob = lit_dhBob := by
  unfold bs_dhBob bs_dhsBSk; rw [h_dhsAPk]; exact cert_dhBob
private theorem h_dhSelfA : bs_dhSelfA = lit_dhSelfA := by
  unfold bs_dhSelfA bs_dhsASk; rw [h_dhsAPk]; exact cert_dhSelfA
private theorem h_pqIkm3 : bs_pqIkm3 = lit_dh3 ++ dagBytes 71 := by
  unfold bs_pqIkm3 bs_kemSs; rw [h_dh3]
private theorem h_pqIkm2 : bs_pqIkm2 = lit_dh2 ++ (lit_dh3 ++ dagBytes 71) := by
  unfold bs_pqIkm2; rw [h_dh2, h_pqIkm3]
private theorem h_pqIkm1 : bs_pqIkm1 = lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)) := by
  unfold bs_pqIkm1; rw [h_dh1, h_pqIkm2]
private theorem h_pqIkm : bs_pqIkm =
    List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71))) := by
  unfold bs_pqIkm bs_disc; rw [h_pqIkm1]
private theorem h_pqPrk : bs_pqPrk = lit_pqPrk := by
  unfold bs_pqPrk bs_zero32; rw [h_pqIkm]; exact cert_pqPrk
private theorem h_keysRk : bs_keysRk = lit_keysRk := by
  unfold bs_keysRk; rw [h_pqPrk, h_pq1]; exact cert_keysRk
private theorem h_keysC2 : bs_keysC2 = lit_keysRk ++ (pqxdhLblFast ++ [0x02#8]) := by
  unfold bs_keysC2; rw [h_keysRk, h_pq2]
private theorem h_keysCk : bs_keysCk = lit_keysCk := by
  unfold bs_keysCk; rw [h_pqPrk, h_keysC2]; exact cert_keysCk
private theorem h_keysC3 : bs_keysC3 = lit_keysCk ++ (pqxdhLblFast ++ [0x03#8]) := by
  unfold bs_keysC3; rw [h_keysCk, h_pq3]
private theorem h_keysPqr : bs_keysPqr = lit_keysPqr := by
  unfold bs_keysPqr; rw [h_pqPrk, h_keysC3]; exact cert_keysPqr
private theorem h_stA0Prk : bs_stA0Prk = lit_stA0Prk := by
  unfold bs_stA0Prk; rw [h_keysRk, h_dhInit]; exact cert_stA0Prk
private theorem h_stA0Rk : bs_stA0Rk = lit_stA0Rk := by
  unfold bs_stA0Rk; rw [h_stA0Prk, h_wr1]; exact cert_stA0Rk
private theorem h_stA0C2 : bs_stA0C2 = lit_stA0Rk ++ (wrLblFast ++ [0x02#8]) := by
  unfold bs_stA0C2; rw [h_stA0Rk, h_wr2]
private theorem h_stA0Cks : bs_stA0Cks = lit_stA0Cks := by
  unfold bs_stA0Cks; rw [h_stA0Prk, h_stA0C2]; exact cert_stA0Cks
private theorem h_stA0Sid : bs_stA0Sid = lit_dhsAPk ++ lit_keysRk := by
  unfold bs_stA0Sid; rw [h_dhsAPk, h_keysRk]
private theorem h_seed1 : bs_seed1 = lit_seed1 := by
  unfold bs_seed1 bs_b1; rw [h_stA0Cks]; exact cert_seed1
private theorem h_stA1Cks : bs_stA1Cks = lit_stA1Cks := by
  unfold bs_stA1Cks bs_b2; rw [h_stA0Cks]; exact cert_stA1Cks
private theorem h_seed2 : bs_seed2 = lit_seed2 := by
  unfold bs_seed2 bs_b1; rw [h_stA1Cks]; exact cert_seed2
private theorem h_stA2Cks : bs_stA2Cks = lit_stA2Cks := by
  unfold bs_stA2Cks bs_b2; rw [h_stA1Cks]; exact cert_stA2Cks
private theorem h_m1Ck : bs_m1Ck = lit_tg36_ck := by
  unfold bs_m1Ck trMsgKeysCkBs trMsgKeysPrkBs bs_salt1
  rw [h_seed1, h_wmk1, cert_tg36_prk]; exact cert_tg36_ck
private theorem h_m1Mk : bs_m1Mk = lit_tg36_mk := by
  unfold bs_m1Mk trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs bs_salt1
  rw [h_seed1, h_wmk1, h_wmk2, cert_tg36_prk, cert_tg36_ck]; exact cert_tg36_mk
private theorem h_m1Iv : bs_m1Iv = lit_tg36_iv := by
  unfold bs_m1Iv trMsgKeysIvBs trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs bs_salt1
  rw [h_seed1, h_wmk1, h_wmk2, h_wmk3, cert_tg36_prk, cert_tg36_ck, cert_tg36_mk]
  exact cert_tg36_iv
private theorem h_ct1 : bs_ct1 = lit_ct1 := by
  unfold bs_ct1 bs_pt1; rw [h_m1Ck, h_m1Iv]; exact cert_ct1
private theorem h_mac1 : bs_mac1 = lit_tg36_fmac.take 8 := by
  unfold bs_mac1 computeMacBs bs_wire1
  rw [h_m1Mk, h_serIkA, h_serIkB, cert_tg36_fmac]
private theorem h_m1 : bs_m1 = dagBytes 106 ++ lit_tg36_fmac.take 8 := by
  unfold bs_m1 bs_wire1; rw [h_mac1]
private theorem h_m2Ck : bs_m2Ck = lit_tg45_ck := by
  unfold bs_m2Ck trMsgKeysCkBs trMsgKeysPrkBs bs_salt2
  rw [h_seed2, h_wmk1, cert_tg45_prk]; exact cert_tg45_ck
private theorem h_m2Mk : bs_m2Mk = lit_tg45_mk := by
  unfold bs_m2Mk trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs bs_salt2
  rw [h_seed2, h_wmk1, h_wmk2, cert_tg45_prk, cert_tg45_ck]; exact cert_tg45_mk
private theorem h_m2Iv : bs_m2Iv = lit_tg45_iv := by
  unfold bs_m2Iv trMsgKeysIvBs trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs bs_salt2
  rw [h_seed2, h_wmk1, h_wmk2, h_wmk3, cert_tg45_prk, cert_tg45_ck, cert_tg45_mk]
  exact cert_tg45_iv
private theorem h_ct2 : bs_ct2 = lit_ct2 := by
  unfold bs_ct2 bs_pt2; rw [h_m2Ck, h_m2Iv]; exact cert_ct2
private theorem h_mac2 : bs_mac2 = lit_tg45_fmac.take 8 := by
  unfold bs_mac2 computeMacBs bs_wire2
  rw [h_m2Mk, h_serIkA, h_serIkB, cert_tg45_fmac]
private theorem h_m2 : bs_m2 = dagBytes 121 ++ lit_tg45_fmac.take 8 := by
  unfold bs_m2 bs_wire2; rw [h_mac2]
private theorem h_stBPrk : bs_stBPrk = lit_stBPrk := by
  unfold bs_stBPrk; rw [h_stA0Rk, h_dhBob]; exact cert_stBPrk
private theorem h_rkB3 : bs_rkB3 = lit_rkB3 := by
  unfold bs_rkB3; rw [h_stBPrk, h_wr1]; exact cert_rkB3
private theorem h_stBC2 : bs_stBC2 = lit_rkB3 ++ (wrLblFast ++ [0x02#8]) := by
  unfold bs_stBC2; rw [h_rkB3, h_wr2]
private theorem h_cksB3 : bs_cksB3 = lit_cksB3 := by
  unfold bs_cksB3; rw [h_stBPrk, h_stBC2]; exact cert_cksB3
private theorem h_selfAPrk : bs_selfAPrk = lit_selfAPrk := by
  unfold bs_selfAPrk; rw [h_stA0Rk, h_dhSelfA]; exact cert_selfAPrk
private theorem h_selfARk : bs_selfARk = lit_selfARk := by
  unfold bs_selfARk; rw [h_selfAPrk, h_wr1]; exact cert_selfARk
private theorem h_selfAC2 : bs_selfAC2 = lit_selfARk ++ (wrLblFast ++ [0x02#8]) := by
  unfold bs_selfAC2; rw [h_selfARk, h_wr2]
private theorem h_selfACkr : bs_selfACkr = lit_selfACkr := by
  unfold bs_selfACkr; rw [h_selfAPrk, h_selfAC2]; exact cert_selfACkr
private theorem h_selfASeed : bs_selfASeed = lit_selfASeed := by
  unfold bs_selfASeed bs_b1; rw [h_selfACkr]; exact cert_selfASeed
private theorem h_selfACk1 : bs_selfACk1 = lit_selfACk1 := by
  unfold bs_selfACk1 bs_b2; rw [h_selfACkr]; exact cert_selfACk1

@[expose] public def tgLit (base macBase : Nat) (prk ck mk iv fmac bsA bsB bsW : HwBytes) :
    List CandEntry :=
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) (fmac.take 8),
   mkNai (ck ++ (wmkLblFast ++ [0x02#8])),
   mkNai (mk ++ (wmkLblFast ++ [0x03#8])),
   mkNai (bsB ++ bsW), mkNai (bsA ++ (bsB ++ bsW))]

private theorem trialGroupCands_eq_tgLit (base macBase : Nat)
    {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac) :
    trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW =
      tgLit base macBase prk ck mk iv fmac bsA bsB bsW := by
  unfold trialGroupCands tgLit
  simp only [forceListBV8_eq, h_wmk1, h_wmk2, h_wmk3, hprk, hck, hmk, hiv, hfmac]

@[expose] public def cleanMasterCsLit : List CandEntry :=
  let serA := [0x05#8] ++ lit_ikAPk
  let serB := [0x05#8] ++ lit_ikBPk
  [mkNai bs_zero32, mkNai bs_disc, mkNai pqxdhLblFast, mkNai wrLblFast,
   mkNai wmkLblFast, mkNai spqrA2BBytes, mkNai spqrB2ABytes,
   mkNai spqrIdx1Bytes, mkNai spqrIdx2Bytes,
   mkNai (pqxdhLblFast ++ [0x01#8]), mkNai (pqxdhLblFast ++ [0x02#8]),
   mkNai (pqxdhLblFast ++ [0x03#8]), mkNai (wrLblFast ++ [0x01#8]),
   mkNai (wrLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x01#8]),
   mkNai (wmkLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x03#8])] ++
  csRands ++
  [mkAi 13 lit_ikAPk, mkAi 14 lit_ikBPk, mkAi 15 lit_spkBPk,
   mkAi 16 lit_ekPk, mkAi 17 lit_dhsAPk, mkAi 18 lit_dhsBPk,
   mkNai serA, mkNai serB,
   mkAi 19 bs_kemCt, mkAi 20 bs_kemSs,
   mkAi 21 lit_dh1, mkAi 22 lit_dh2, mkAi 23 lit_dh3,
   mkAi 24 lit_dhInit, mkAi 25 lit_dhBob, mkAi 26 lit_dhSelfA] ++
  [mkNai (lit_dh3 ++ dagBytes 71),
   mkNai (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)),
   mkNai (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71))),
   mkNai (List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)))),
   mkAi 27 lit_pqPrk, mkAi 28 lit_keysRk, mkNai (lit_keysRk ++ (pqxdhLblFast ++ [0x02#8])),
   mkAi 29 lit_keysCk, mkNai (lit_keysCk ++ (pqxdhLblFast ++ [0x03#8])), mkAi 30 lit_keysPqr,
   mkAi 31 lit_stA0Prk, mkAi 32 lit_stA0Rk, mkNai (lit_stA0Rk ++ (wrLblFast ++ [0x02#8])),
   mkAi 33 lit_stA0Cks, mkNai (lit_dhsAPk ++ lit_keysRk),
   mkAi 34 lit_seed1, mkAi 35 lit_stA1Cks,
   mkAi 40 lit_ct1, mkNai bs_wire1, mkNai (dagBytes 106 ++ lit_tg36_fmac.take 8),
   mkAi 43 lit_seed2, mkAi 44 lit_stA2Cks,
   mkAi 49 lit_ct2, mkNai bs_wire2, mkNai (dagBytes 121 ++ lit_tg45_fmac.take 8),
   mkAi 52 lit_stBPrk, mkAi 53 lit_rkB3, mkNai (lit_rkB3 ++ (wrLblFast ++ [0x02#8])),
   mkAi 54 lit_cksB3,
   mkAi 55 lit_selfAPrk, mkAi 56 lit_selfARk, mkNai (lit_selfARk ++ (wrLblFast ++ [0x02#8])),
   mkAi 57 lit_selfACkr, mkAi 58 lit_selfASeed, mkAi 59 lit_selfACk1] ++
  (concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Fast, bs_b0, bs_b0] bs_ikASk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b0] bs_ikBSk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b1] bs_spkBSk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b1, bs_b0] bs_pqskB) ++
  (tgLit 36 41 lit_tg36_prk lit_tg36_ck lit_tg36_mk lit_tg36_iv lit_tg36_fmac serA serB (dagBytes 106) ++
   tgLit 45 50 lit_tg45_prk lit_tg45_ck lit_tg45_mk lit_tg45_iv lit_tg45_fmac serA serB (dagBytes 121) ++
   tgLit 60 64 lit_tg60_prk lit_tg60_ck lit_tg60_mk lit_tg60_iv lit_tg60_fmac serA serB (dagBytes 121) ++
   tgLit 66 70 lit_tg66_prk lit_tg66_ck lit_tg66_mk lit_tg66_iv lit_tg66_fmac serA serB (dagBytes 121) ++
   tgLit 72 76 lit_tg72_prk lit_tg72_ck lit_tg72_mk lit_tg72_iv lit_tg72_fmac serB serA (dagBytes 106) ++
   tgLit 78 82 lit_tg78_prk lit_tg78_ck lit_tg78_mk lit_tg78_iv lit_tg78_fmac serB serA (dagBytes 106) ++
   tgLit 84 88 lit_tg84_prk lit_tg84_ck lit_tg84_mk lit_tg84_iv lit_tg84_fmac serB serA (dagBytes 106) ++
   tgLit 90 94 lit_tg90_prk lit_tg90_ck lit_tg90_mk lit_tg90_iv lit_tg90_fmac serA serB (dagBytes 106) ++
   tgLit 96 100 lit_tg96_prk lit_tg96_ck lit_tg96_mk lit_tg96_iv lit_tg96_fmac serA serB (dagBytes 106))

public theorem cleanMasterCs_eq_lit : cleanMasterCs = cleanMasterCsLit := by
  have htg36 : trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      tgLit 36 41 lit_tg36_prk lit_tg36_ck lit_tg36_mk lit_tg36_iv lit_tg36_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106) := by
    unfold bs_salt1 bs_wire1; rw [h_seed1, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 36 41 cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac
  have htg45 : trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2 =
      tgLit 45 50 lit_tg45_prk lit_tg45_ck lit_tg45_mk lit_tg45_iv lit_tg45_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 121) := by
    unfold bs_salt2 bs_wire2; rw [h_seed2, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 45 50 cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv cert_tg45_fmac
  have htg60 : trialGroupCands 60 64 bs_zero32 bs_seed2 bs_serIkA bs_serIkB bs_wire2 =
      tgLit 60 64 lit_tg60_prk lit_tg60_ck lit_tg60_mk lit_tg60_iv lit_tg60_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 121) := by
    unfold bs_zero32 bs_wire2; rw [h_seed2, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 60 64 cert_tg60_prk cert_tg60_ck cert_tg60_mk cert_tg60_iv cert_tg60_fmac
  have htg66 : trialGroupCands 66 70 bs_salt1 bs_seed2 bs_serIkA bs_serIkB bs_wire2 =
      tgLit 66 70 lit_tg66_prk lit_tg66_ck lit_tg66_mk lit_tg66_iv lit_tg66_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 121) := by
    unfold bs_salt1 bs_wire2; rw [h_seed2, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 66 70 cert_tg66_prk cert_tg66_ck cert_tg66_mk cert_tg66_iv cert_tg66_fmac
  have htg72 : trialGroupCands 72 76 bs_zero32 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 =
      tgLit 72 76 lit_tg72_prk lit_tg72_ck lit_tg72_mk lit_tg72_iv lit_tg72_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106) := by
    unfold bs_zero32 bs_wire1; rw [h_selfASeed, h_serIkB, h_serIkA]
    exact trialGroupCands_eq_tgLit 72 76 cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac
  have htg78 : trialGroupCands 78 82 bs_salt1 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 =
      tgLit 78 82 lit_tg78_prk lit_tg78_ck lit_tg78_mk lit_tg78_iv lit_tg78_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106) := by
    unfold bs_salt1 bs_wire1; rw [h_selfASeed, h_serIkB, h_serIkA]
    exact trialGroupCands_eq_tgLit 78 82 cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac
  have htg84 : trialGroupCands 84 88 bs_salt2 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 =
      tgLit 84 88 lit_tg84_prk lit_tg84_ck lit_tg84_mk lit_tg84_iv lit_tg84_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106) := by
    unfold bs_salt2 bs_wire1; rw [h_selfASeed, h_serIkB, h_serIkA]
    exact trialGroupCands_eq_tgLit 84 88 cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac
  have htg90 : trialGroupCands 90 94 bs_zero32 bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      tgLit 90 94 lit_tg90_prk lit_tg90_ck lit_tg90_mk lit_tg90_iv lit_tg90_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106) := by
    unfold bs_zero32 bs_wire1; rw [h_seed1, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 90 94 cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv cert_tg90_fmac
  have htg96 : trialGroupCands 96 100 bs_salt2 bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      tgLit 96 100 lit_tg96_prk lit_tg96_ck lit_tg96_mk lit_tg96_iv lit_tg96_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106) := by
    unfold bs_salt2 bs_wire1; rw [h_seed1, h_serIkA, h_serIkB]
    exact trialGroupCands_eq_tgLit 96 100 cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv cert_tg96_fmac
  unfold cleanMasterCs cleanMasterCsLit csLits csSecrets
    secIkAPrefixesBs secIkBPrefixesBs secSpkBPrefixesBs secPqskBPrefixesBs
    csPksAndKem csPqxdhAndChains csTrials
  rw [htg36, htg45, htg60, htg66, htg72, htg78, htg84, htg90, htg96,
      pqxdhLabelBytes_eq_fast, whisperRatchetBytes_eq_fast, whisperMessageKeysBytes_eq_fast,
      aliceUtf8Bytes_eq_fast, bobUtf8Bytes_eq_fast,
      h_pq1, h_pq2, h_pq3, h_wr1, h_wr2, h_wmk1, h_wmk2, h_wmk3,
      h_ikAPk, h_ikBPk, h_spkBPk, h_ekPk, h_dhsAPk, h_dhsBPk, h_serIkA, h_serIkB,
      h_dh1, h_dh2, h_dh3, h_dhInit, h_dhBob, h_dhSelfA,
      h_pqIkm3, h_pqIkm2, h_pqIkm1, h_pqIkm,
      h_pqPrk, h_keysRk, h_keysC2, h_keysCk, h_keysC3, h_keysPqr,
      h_stA0Prk, h_stA0Rk, h_stA0C2, h_stA0Cks, h_stA0Sid,
      h_seed1, h_stA1Cks, h_ct1, h_m1, h_seed2, h_stA2Cks, h_ct2, h_m2,
      h_stBPrk, h_rkB3, h_stBC2, h_cksB3,
      h_selfAPrk, h_selfARk, h_selfAC2, h_selfACkr, h_selfASeed, h_selfACk1]

public theorem masterCandOk_cleanMasterCs : masterCandOk cleanMasterCs = true := by
  rw [cleanMasterCs_eq_lit]
  decide +kernel

private theorem kyber_clean_enc :
    kyber1024EncapsBounded defaultKyberFuel bs_pqpkB bs_kyberEnt =
      some (bs_kemCt, bs_kemSs) := cert_kyber_enc

private theorem kyber_clean_dec :
    kyber1024DecapsBounded defaultKyberFuel (setup.kyberSec.drop 1) (dagBytes 70) =
      some (dagBytes 71) := cert_kyber_dec

private theorem computeTrMacFast_eq_lit {bsSalt bsSeed bsA bsB bsW prk ck mk fmac : HwBytes}
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac) :
    computeTrMacFast bsSalt bsSeed bsA bsB bsW = fmac.take 8 := by
  rw [computeTrMacFast_eq_fast]
  unfold computeTrMacFast' hkdfBlock2Fast hkdfBlock1Fast
  simp only [forceListBV8_eq, hprk, hck, hmk, hfmac]

private theorem allCleanBytePins_props :
    bs_spkBPk = dagBytes 33 ∧
    bs_ekPk = dagBytes 68 ∧
    bs_dhsAPk = dagBytes 73 ∧
    bs_serIkA = dagBytes 28 ∧
    bs_serIkB = dagBytes 31 ∧
    bs_m1Ck.length = 32 ∧ 16 ≤ bs_m1Iv.length ∧
    bs_ct1 = dagBytes 105 ∧
    trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat, ratchetKey := dagBytes 73,
        counter := 0, previousCounter := 0, ciphertext := dagBytes 105 }
      (dagBytes 22) = dagBytes 106 ∧
    bs_mac1 = dagBytes 110 ∧
    bs_m1 = dagBytes 111 ∧
    bs_m2Ck.length = 32 ∧ 16 ≤ bs_m2Iv.length ∧
    bs_ct2 = dagBytes 120 ∧
    trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat, ratchetKey := dagBytes 73,
        counter := 1, previousCounter := 0, ciphertext := dagBytes 120 }
      (dagBytes 24) = dagBytes 121 ∧
    bs_mac2 = dagBytes 125 ∧
    bs_m2 = dagBytes 126 ∧
    computeTrMacFast bs_zero32 bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast (dagBytes 21) bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast (dagBytes 23) bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast lit_saltB2A1 bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast bs_zero32 bs_seed1 (dagBytes 28) (dagBytes 31) (dagBytes 106) ≠ dagBytes 110 := by
  refine ⟨h_spkBPk.trans lit_spkBPk_eq_dag,
          h_ekPk.trans lit_ekPk_eq_dag,
          h_dhsAPk.trans lit_dhsAPk_eq_dag,
          h_serIkA.trans lit_serIkA_eq_dag,
          h_serIkB.trans lit_serIkB_eq_dag,
          by rw [h_m1Ck]; exact lit_m1Ck_len,
          by rw [h_m1Iv]; exact lit_m1Iv_len,
          h_ct1.trans lit_ct1_eq_dag,
          cert_trWire_ev1,
          h_mac1.trans lit_mac1_eq_dag,
          h_m1.trans lit_m1_eq_dag,
          by rw [h_m2Ck]; exact lit_m2Ck_len,
          by rw [h_m2Iv]; exact lit_m2Iv_len,
          h_ct2.trans lit_ct2_eq_dag,
          cert_trWire_ev2,
          h_mac2.trans lit_mac2_eq_dag,
          h_m2.trans lit_m2_eq_dag,
          ?_, ?_, ?_, ?_, ?_⟩
  · unfold bs_zero32
    rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
        computeTrMacFast_eq_lit cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_fmac]
    exact lit_tg72_mac_ne
  · rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
        computeTrMacFast_eq_lit cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_fmac]
    exact lit_tg78_mac_ne
  · rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
        computeTrMacFast_eq_lit cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_fmac]
    exact lit_tg84_mac_ne
  · rw [computeTrMacFast_eq_fast, h_selfASeed]
    exact cert_mac_ne_saltB2A1
  · unfold bs_zero32
    rw [h_seed1, ← lit_serIkA_eq_dag, ← lit_serIkB_eq_dag,
        computeTrMacFast_eq_lit cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_fmac]
    exact lit_tg90_mac_ne

private theorem h_spqrA0 : bs_spqrA0 = lit_spqrA0 := by
  unfold bs_spqrA0; rw [h_keysPqr]; exact cert_spqr_init_a0
private theorem h_spqrB0 : bs_spqrB0 = lit_spqrB0 := by
  unfold bs_spqrB0; rw [h_keysPqr]; exact cert_spqr_init_b0
private theorem h_spqrA1 : bs_spqrA1 = lit_spqrA1 := rfl
private theorem h_spqrA2 : bs_spqrA2 = lit_spqrA2 := by
  unfold bs_spqrA2 spqrSendStateFast bs_coins2; rw [h_spqrA1, cert_spqr_send2_eval]
private theorem h_spqrB3 : bs_spqrB3 = lit_spqrB3 := by
  unfold bs_spqrB3 bs_pqm2; rw [h_spqrB0]; exact cert_spqr_recv_b0_state
private theorem h_spqrB4 : bs_spqrB4 = lit_spqrB4 := by
  unfold bs_spqrB4 spqrRecvStateFast bs_pqm1; rw [h_spqrB3, cert_spqr_recv_b3_eval]

private theorem allSpqrChecks_props :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState bs_spqrA0 bs_coins1 = bs_spqrA1 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx1Bytes) = bs_salt1 ∧
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg bs_spqrA0 bs_coins1 = bs_pqm1 ∧
    spqrSendFuelOk defaultKyberFuel bs_spqrA1 bs_coins2 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrSendKeyFast defaultKyberFuel bs_spqrA1 bs_coins2) = bs_salt2 ∧
    spqrSendMsgFast defaultKyberFuel bs_spqrA1 bs_coins2 = bs_pqm2 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx2Bytes) = bs_salt2 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB0 bs_pqm2 = true ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB3 bs_pqm1 = true ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA0 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrA0 bs_pqm1) = lit_saltB2A1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA1 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrA1 bs_pqm1) = lit_saltB2A1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA2 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrA2 bs_pqm1) = lit_saltB2A1 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrB3 bs_pqm1) = bs_salt1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB4 bs_pqm1 = true ∧
    (DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrB4 bs_pqm1) = bs_salt1 ∨
     DY.Libsignal.Composed.Refinement.spqrKeyBytes
      (spqrRecvKeyFast defaultKyberFuel bs_spqrB4 bs_pqm1) = bs_zero32) := by
  refine ⟨by unfold bs_coins1 bs_spqrA1; rw [h_spqrA0]; exact realSpqrSendState_a0_eq,
          by unfold bs_salt1; rw [h_keysPqr]; exact cert_spqr_ck1,
          by unfold bs_coins1 bs_pqm1; rw [h_spqrA0]; exact realSpqrSendMsg_a0_eq,
          by unfold bs_coins2; rw [h_spqrA1]; exact cert_spqr_send2_fuel,
          by unfold spqrSendKeyFast bs_coins2 bs_salt2; rw [h_spqrA1, cert_spqr_send2_eval]; exact cert_spqr_k2_eq,
          by unfold spqrSendMsgFast bs_coins2 bs_pqm2; rw [h_spqrA1, cert_spqr_send2_eval],
          by unfold bs_salt2; rw [h_keysPqr]; exact cert_spqr_ck2,
          by unfold bs_pqm2; rw [h_spqrB0]; exact cert_spqr_recv_b0_fuel,
          by unfold bs_pqm1; rw [h_spqrB3]; exact cert_spqr_recv_b3_fuel,
          by unfold bs_pqm1; rw [h_spqrA0]; exact cert_spqr_recv_a0_fuel,
          by unfold bs_pqm1; rw [h_spqrA0]; exact cert_spqr_recv_a0_key,
          by unfold bs_pqm1; rw [h_spqrA1]; exact cert_spqr_recv_a1_fuel,
          by unfold bs_pqm1; rw [h_spqrA1]; exact cert_spqr_recv_a1_key,
          by unfold bs_pqm1; rw [h_spqrA2]; exact cert_spqr_recv_a2_fuel,
          by unfold bs_pqm1; rw [h_spqrA2]; exact cert_spqr_recv_a2_key,
          by unfold spqrRecvKeyFast bs_pqm1 bs_salt1; rw [h_spqrB3, cert_spqr_recv_b3_eval]; exact cert_spqr_kb4_eq,
          by unfold bs_pqm1; rw [h_spqrB4]; exact cert_spqr_recv_b4_fuel,
          Or.inr (by unfold bs_pqm1 bs_zero32; rw [h_spqrB4]; exact cert_spqr_recv_b4_key)⟩
-- Symbolic tag lookup table (`1..101`) matching every `ai = true` tag above
public noncomputable def trialGroupTagTerm (salt seed a b w : DY.Bytes) (off : Nat) : DY.Bytes :=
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

public noncomputable def cleanTagTerm (tag : Nat) : DY.Bytes :=
  let dh1 := DY.X25519.agree spkBPkClean ikASkClean
  let dh2 := DY.X25519.agree ikBPkClean (randTerm 22 32)
  let dh3 := DY.X25519.agree spkBPkClean (randTerm 22 32)
  let kemSs := (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2
  let pqIkm := DY.Concat.concat dagT_6
    (DY.Concat.concat dh1 (DY.Concat.concat dh2 (DY.Concat.concat dh3 kemSs)))
  let pqPrk := DY.KdfExtract.kdfExtract dagT_7 pqIkm
  let keysRk := DY.KdfExtract.kdfExtract pqPrk (DY.Concat.concat dagT_8 (litByte 1))
  let keysCk := DY.KdfExtract.kdfExtract pqPrk
    (DY.Concat.concat keysRk (DY.Concat.concat dagT_8 (litByte 2)))
  let keysPqr := DY.KdfExtract.kdfExtract pqPrk
    (DY.Concat.concat keysCk (DY.Concat.concat dagT_8 (litByte 3)))
  let dhInit := DY.X25519.agree spkBPkClean (randTerm 24 32)
  let stA0Prk := DY.KdfExtract.kdfExtract keysRk dhInit
  let stA0Rk := DY.KdfExtract.kdfExtract stA0Prk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let stA0Cks := DY.KdfExtract.kdfExtract stA0Prk
    (DY.Concat.concat stA0Rk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let seed1 := (kdfCk stA0Clean.cks).2
  let cks1 := (stA1Clean 64).cks
  let seed2 := (kdfCk (stA1Clean 64).cks).2
  let cks2 := (stA2Clean 64 64).cks
  let dhBob := DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) dhsBClean
  let stBPrk := DY.KdfExtract.kdfExtract stA0Clean.rk dhBob
  let rkB3 := DY.KdfExtract.kdfExtract stBPrk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let cksB3 := DY.KdfExtract.kdfExtract stBPrk
    (DY.Concat.concat rkB3 (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let dhSelfA := DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) (randTerm 24 32)
  let selfAPrk := DY.KdfExtract.kdfExtract stA0Clean.rk dhSelfA
  let selfARk := DY.KdfExtract.kdfExtract selfAPrk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let selfACkr := DY.KdfExtract.kdfExtract selfAPrk
    (DY.Concat.concat selfARk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let selfASeed := (kdfCk selfACkr).2
  let selfACk1 := (kdfCk selfACkr).1
  if tag = 1 then randTerm 0 32
  else if tag = 2 then randTerm 5 32
  else if tag = 3 then randTerm 10 32
  else if tag = 4 then randTerm 16 64
  else if tag = 5 then randTerm 22 32
  else if tag = 6 then randTerm 23 32
  else if tag = 7 then randTerm 24 32
  else if tag = 8 then randTerm 32 64
  else if tag = 9 then randTerm 39 64
  else if tag = 10 then randTerm 45 32
  else if tag = 11 then randTerm 31 32
  else if tag = 12 then randTerm 38 32
  else if tag = 13 then DY.DiffieHellman.dhPk (randTerm 0 32)
  else if tag = 14 then DY.DiffieHellman.dhPk (randTerm 5 32)
  else if tag = 15 then DY.DiffieHellman.dhPk (randTerm 10 32)
  else if tag = 16 then DY.DiffieHellman.dhPk (randTerm 22 32)
  else if tag = 17 then DY.DiffieHellman.dhPk (randTerm 24 32)
  else if tag = 18 then DY.DiffieHellman.dhPk (randTerm 45 32)
  else if tag = 19 then (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).1
  else if tag = 20 then kemSs
  else if tag = 21 then dh1
  else if tag = 22 then dh2
  else if tag = 23 then dh3
  else if tag = 24 then dhInit
  else if tag = 25 then dhBob
  else if tag = 26 then dhSelfA
  else if tag = 27 then pqPrk
  else if tag = 28 then keysRk
  else if tag = 29 then keysCk
  else if tag = 30 then keysPqr
  else if tag = 31 then stA0Prk
  else if tag = 32 then stA0Rk
  else if tag = 33 then stA0Cks
  else if tag = 34 then seed1
  else if tag = 35 then cks1
  else if 36 ≤ tag ∧ tag < 40 then
    trialGroupTagTerm (salt1Clean 64) seed1 stA0Clean.myIk stA0Clean.peerIk
      (msg1Clean 64).wire (tag - 36)
  else if tag = 40 then (msg1Clean 64).ciphertext
  else if tag = 41 ∨ tag = 42 then
    trialGroupTagTerm (salt1Clean 64) seed1 stA0Clean.myIk stA0Clean.peerIk
      (msg1Clean 64).wire (tag - 37)
  else if tag = 43 then seed2
  else if tag = 44 then cks2
  else if 45 ≤ tag ∧ tag < 49 then
    trialGroupTagTerm (salt2Clean 64 64) seed2 stA0Clean.myIk stA0Clean.peerIk
      (msg2Clean 64 64).wire (tag - 45)
  else if tag = 49 then (msg2Clean 64 64).ciphertext
  else if tag = 50 ∨ tag = 51 then
    trialGroupTagTerm (salt2Clean 64 64) seed2 stA0Clean.myIk stA0Clean.peerIk
      (msg2Clean 64 64).wire (tag - 46)
  else if tag = 52 then stBPrk
  else if tag = 53 then rkB3
  else if tag = 54 then cksB3
  else if tag = 55 then selfAPrk
  else if tag = 56 then selfARk
  else if tag = 57 then selfACkr
  else if tag = 58 then selfASeed
  else if tag = 59 then selfACk1
  else if 60 ≤ tag ∧ tag < 66 then
    trialGroupTagTerm DY.Spqr.zeroKey seed2 stA0Clean.myIk stA0Clean.peerIk
      (msg2Clean 64 64).wire (tag - 60)
  else if 66 ≤ tag ∧ tag < 72 then
    trialGroupTagTerm (salt1Clean 64) seed2 stA0Clean.myIk stA0Clean.peerIk
      (msg2Clean 64 64).wire (tag - 66)
  else if 72 ≤ tag ∧ tag < 78 then
    trialGroupTagTerm DY.Spqr.zeroKey selfASeed stA0Clean.peerIk stA0Clean.myIk
      (msg1Clean 64).wire (tag - 72)
  else if 78 ≤ tag ∧ tag < 84 then
    trialGroupTagTerm (salt1Clean 64) selfASeed stA0Clean.peerIk stA0Clean.myIk
      (msg1Clean 64).wire (tag - 78)
  else if 84 ≤ tag ∧ tag < 90 then
    trialGroupTagTerm (salt2Clean 64 64) selfASeed stA0Clean.peerIk stA0Clean.myIk
      (msg1Clean 64).wire (tag - 84)
  else if 90 ≤ tag ∧ tag < 96 then
    trialGroupTagTerm DY.Spqr.zeroKey seed1 stA0Clean.myIk stA0Clean.peerIk
      (msg1Clean 64).wire (tag - 90)
  else if 96 ≤ tag ∧ tag < 102 then
    trialGroupTagTerm (salt2Clean 64 64) seed1 stA0Clean.myIk stA0Clean.peerIk
      (msg1Clean 64).wire (tag - 96)
  else DY.Spqr.zeroKey

public noncomputable def cleanShapeFn (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tag : Nat) : DY.Bytes :=
  (gamma' interp S (gClean g) (cleanTagTerm tag)).shape


@[expose] public def SafeAndBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (master : List CandEntry) (bs : HwBytes) (t : DY.Bytes) : Prop :=
  gamma interp S (gClean g) t = bs ∧
  SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) master t

public theorem sab_congr_bs {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry} {bs₁ bs₂ : HwBytes} {t : DY.Bytes}
    (h : SafeAndBytes interp S g pts master bs₁ t) (heq : bs₁ = bs₂) :
    SafeAndBytes interp S g pts master bs₂ t :=
  ⟨h.1.trans heq, h.2⟩

private theorem sab_congr_term {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry} {bs : HwBytes} {t₁ t₂ : DY.Bytes}
    (h : SafeAndBytes interp S g pts master bs t₁) (heq : t₂ = t₁) :
    SafeAndBytes interp S g pts master bs t₂ :=
  heq ▸ h

private theorem sab_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0)
    (hγ : gamma interp S (gClean g) (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → randTerm ts sz = cleanShapeFn interp S g tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts)
    (hmem : ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ master) :
    SafeAndBytes interp S g pts master bs (randTerm ts sz) := by
  refine ⟨hγ, fun x hx => ?_⟩
  rw [gamma'_randTerm_nz interp S (gClean g) hsz] at hx
  dsimp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  have hσ : (gClean g).σ ts sz = bs := by
    rw [← gamma_randTerm_nz interp S (gClean g) hsz, hγ]
  exact Or.inr (Or.inr ⟨_, hmem, ⟨hσ.symm, fun _ => rfl, hsh, hpt⟩⟩)

private theorem sab_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} {bs : HwBytes}
    (h : ba.size < 8) (hob : DY.Libsignal.Composed.Refinement.ofByteArray ba = bs) :
    SafeAndBytes interp S g pts master bs (DY.Literal.literalToBytes ba) :=
  ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, safeMemoReal_lit_short h⟩

private theorem sab_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} {bs : HwBytes}
    (hob : DY.Libsignal.Composed.Refinement.ofByteArray ba = bs)
    (hmem : mkNai bs ∈ master) :
    SafeAndBytes interp S g pts master bs (DY.Literal.literalToBytes ba) := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, fun x hx => ?_⟩
  rw [gamma'_literalToBytes] at hx
  dsimp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inr ⟨mkNai bs, hmem, ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
  intro h
  change assumedInjective ({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack = true at h
  rw [assumedInjective_lit ⟨ba⟩] at h
  cases h

private theorem sab_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) {bsA bsB : HwBytes} {a b : DY.Bytes}
    (ha : SafeAndBytes interp S g pts master bsA a)
    (hb : SafeAndBytes interp S g pts master bsB b)
    (hmem : mkNai bsOut ∈ master)
    (hout : bsA ++ bsB = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut (DY.Concat.concat a b) := by
  have hγ : gamma interp S (gClean g) (DY.Concat.concat a b) = bsOut := by
    rw [gamma_concat, ha.1, hb.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
  · refine Or.inr (Or.inr ⟨mkNai bsOut, hmem, ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    · rw [hx2]; exact hγ.symm
    · intro h; rw [hx1, ai_concat_eq] at h; cases h
  · exact ha.2 x hxa
  · exact hb.2 x hxb

private theorem sab_concatPrefixes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {psBs : List HwBytes} {ps : List DY.Bytes} {bsS : HwBytes} {s : DY.Bytes}
    (hall : List.Forall₂ (SafeAndBytes interp S g pts master) psBs ps)
    (hs : SafeAndBytes interp S g pts master bsS s)
    (hsub : ∀ c ∈ concatPrefixesCands psBs bsS, c ∈ master) :
    SafeAndBytes interp S g pts master (concatPrefixesBs psBs bsS)
      (_root_.Comparse.concatPrefixes ps s) := by
  induction hall with
  | nil => rw [concatPrefixes_nil]; exact hs
  | @cons p _ ps _ hp _ ih =>
    rw [concatPrefixes_cons]
    exact sab_concat (p ++ concatPrefixesBs ps bsS) hp
      (ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)))
      (hsub _ List.mem_cons_self)

private theorem sab_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsSk : HwBytes} {sk : DY.Bytes}
    (hsk : SafeAndBytes interp S g pts master bsSk sk)
    (hlen : bsSk.length = 32)
    (hsh : tag ≠ 0 → (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk sk)).shape =
      cleanShapeFn interp S g tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hout : x25519PubBytesFast bsSk = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut (DY.DiffieHellman.dhPk sk) := by
  have hsk32 : (gamma interp S (gClean g) sk).length = 32 := by rw [hsk.1]; exact hlen
  have hpk := gamma'_dhPk_real S (gClean g) hReal hsk32
  have hγ : gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk) = bsOut := by
    rw [gamma_dhPk_real S (gClean g) hReal hsk32, hsk.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hpk] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hx_sk
  · refine Or.inr (Or.inr ⟨mkAi tag bsOut, hmem,
      ⟨by change bsOut = x25519PubBytesFast (gamma interp S (gClean g) sk); rw [hsk.1, hout],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hpk] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hsk.2 x hx_sk

private theorem sab_agree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bs1 bs2 bsPk1 bsPk2 : HwBytes} {sk1 sk2 : DY.Bytes}
    (hsk1 : SafeAndBytes interp S g pts master bs1 sk1)
    (hsk2 : SafeAndBytes interp S g pts master bs2 sk2)
    (hpk1 : SafeAndBytes interp S g pts master bsPk1 (DY.DiffieHellman.dhPk sk1))
    (hpk2 : SafeAndBytes interp S g pts master bsPk2 (DY.DiffieHellman.dhPk sk2))
    (hlen1 : bs1.length = 32) (hlen2 : bs2.length = 32)
    (hsh : tag ≠ 0 →
      (gamma' interp S (gClean g) (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1)).shape =
        cleanShapeFn interp S g tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hout : x25519DhBytesFast bs1 bsPk2 = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1) := by
  have hsk1_32 : (gamma interp S (gClean g) sk1).length = 32 := by rw [hsk1.1]; exact hlen1
  have hsk2_32 : (gamma interp S (gClean g) sk2).length = 32 := by rw [hsk2.1]; exact hlen2
  have hpk2_eq : x25519PubBytesFast bs2 = bsPk2 := by
    rw [← hsk2.1, ← gamma_dhPk_real S (gClean g) hReal hsk2_32, hpk2.1]
  have hγ_ag := gamma_agree_dhPk_real S (gClean g) hc hReal hsk1_32 hsk2_32
  rw [hsk1.1, hsk2.1, hpk2_eq, hout] at hγ_ag
  refine ⟨hγ_ag, fun x hx => ?_⟩
  set u := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1
  have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk2) =
      DY.DiffieHellman.dhPk sk2 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq sk2
  have hu_eq : u =
      if sk1 ≤ sk2 then
        ({ pk := DY.DiffieHellman.dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]
    unfold DY.X25519.agree
    rw [hnorm]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (DY.DiffieHellman.dhPk sk2).view? DY.DiffieHellman.DhPk.SubF =
        some ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes) :=
      DY.BytesView.view_pack ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    rw [hview]
    rfl
  have hpk1_len : (gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S (gClean g) hReal hsk1_32, x25519PubBytesFast_length]
  have hpk2_len : (gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S (gClean g) hReal hsk2_32, x25519PubBytesFast_length]
  by_cases hord : sk1 ≤ sk2
  · have hu1 : u = ({ pk := DY.DiffieHellman.dhPk sk2, sk := sk1 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S (gClean g) hReal hpk2_len hsk1_32
    rw [← hu1] at hdh
    have hbytes_u : (gamma' interp S (gClean g) u).bytes = bsOut := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk2 | hx_sk1
    · exact Or.inr (Or.inr ⟨_, hmem,
        ⟨hbytes_u.symm, fun _ => rfl,
         fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk2.2 x hx_pk2
    · exact hsk1.2 x hx_sk1
  · have hu2 : u = ({ pk := DY.DiffieHellman.dhPk sk1, sk := sk2 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S (gClean g) hReal hpk1_len hsk2_32
    rw [← hu2] at hdh
    have hbytes_u : (gamma' interp S (gClean g) u).bytes = bsOut := hγ_ag
    rw [hdh] at hx hbytes_u
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx_pk1 | hx_sk2
    · exact Or.inr (Or.inr ⟨_, hmem,
        ⟨hbytes_u.symm, fun _ => rfl,
         fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk1.2 x hx_pk1
    · exact hsk2.2 x hx_sk2

private theorem sab_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsS bsI : HwBytes} {salt ikm : DY.Bytes}
    (hs : SafeAndBytes interp S g pts master bsS salt)
    (hi : SafeAndBytes interp S g pts master bsI ikm)
    (hsh : tag ≠ 0 → (gamma' interp S (gClean g) (DY.KdfExtract.kdfExtract salt ikm)).shape =
      cleanShapeFn interp S g tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hout : hmacSha256Fast bsS bsI = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut
      (DY.KdfExtract.kdfExtract salt ikm) := by
  have hk := gamma'_kdfExtract_real S (gClean g) hReal salt ikm
  have hγ : gamma interp S (gClean g) (DY.KdfExtract.kdfExtract salt ikm) = bsOut := by
    unfold gamma; rw [hk]; dsimp only [DY.Libsignal.Composed.Refinement.node]
    rw [← gamma, ← gamma, hs.1, hi.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hk] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxs | hxi
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut =
            hmacSha256Fast (gamma interp S (gClean g) salt) (gamma interp S (gClean g) ikm)
          rw [hs.1, hi.1, hout],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hs.2 x hxs
  · exact hi.2 x hxi

private theorem sab_symEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsK bsIv bsM : HwBytes} {k iv m : DY.Bytes}
    (hk : SafeAndBytes interp S g pts master bsK k)
    (hiv : SafeAndBytes interp S g pts master bsIv iv)
    (hm : SafeAndBytes interp S g pts master bsM m)
    (hk32 : bsK.length = 32) (hiv16 : 16 ≤ bsIv.length)
    (hsh : tag ≠ 0 → (gamma' interp S (gClean g) (DY.SymEnc.symEnc k iv m)).shape =
      cleanShapeFn interp S g tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hout : aesCbcEncryptFast bsK bsIv bsM = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut
      (DY.SymEnc.symEnc k iv m) := by
  have hk_len : (gamma interp S (gClean g) k).length = 32 := by rw [hk.1]; exact hk32
  have hiv_len : 16 ≤ (gamma interp S (gClean g) iv).length := by rw [hiv.1]; exact hiv16
  have hse := gamma'_symEnc_real (m := m) S (gClean g) hReal hk_len hiv_len
  have hγ : gamma interp S (gClean g) (DY.SymEnc.symEnc k iv m) = bsOut := by
    rw [gamma_symEnc_real (m := m) S (gClean g) hReal hk_len hiv_len, hk.1, hiv.1, hm.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hse] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxk | hxiv | hxm
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut =
            aesCbcEncryptFast (gamma interp S (gClean g) k) (gamma interp S (gClean g) iv)
              (gamma interp S (gClean g) m)
          rw [hk.1, hiv.1, hm.1, hout],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact hk.2 x hxk
  · exact hiv.2 x hxiv
  · exact hm.2 x hxm

private theorem sab_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) {tag : Nat} {bsA : HwBytes} {a : DY.Bytes}
    (ha : SafeAndBytes interp S g pts master bsA a)
    (hsh : tag ≠ 0 → (gamma' interp S (gClean g) (DY.Trunc.trunc8 a)).shape =
      cleanShapeFn interp S g tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hout : bsA.take 8 = bsOut := by rfl) :
    SafeAndBytes interp S g pts master bsOut (DY.Trunc.trunc8 a) := by
  have ht8 := gamma'_trunc8 interp S (gClean g) a
  have hγ : gamma interp S (gClean g) (DY.Trunc.trunc8 a) = bsOut := by
    rw [gamma_trunc8, ha.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [ht8] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hx
  rcases hx with rfl | hxa
  · exact Or.inr (Or.inr ⟨_, hmem,
      ⟨by change bsOut = (gamma interp S (gClean g) a).take 8; rw [ha.1, hout],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · exact ha.2 x hxa

private theorem sab_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {ver : UInt8} {rk : DY.Bytes} {c pc : UInt32} {ct pq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {wireBs : HwBytes}
    (hγw : gamma interp S (gClean g) (DY.TrWire.trWireMsg ver rk c pc ct pq ev) = wireBs)
    (hrk : SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) master rk)
    (hct : SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) master ct)
    (hpq : SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) master pq)
    (hmem : mkNai wireBs ∈ master) :
    SafeAndBytes interp S g pts master wireBs (DY.TrWire.trWireMsg ver rk c pc ct pq ev) := by
  have htw := gamma'_trWireMsg interp S (gClean g) ver rk c pc ct pq ev
  have hbw : (gamma' interp S (gClean g) (DY.TrWire.trWireMsg ver rk c pc ct pq ev)).bytes =
      wireBs := hγw
  rw [htw] at hbw
  refine ⟨hγw, fun x hx => ?_⟩
  rw [htw] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · refine Or.inr (Or.inr ⟨mkNai wireBs, hmem, ⟨hbw.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    rw [assumedInjective_trWireMsg]; intro h; cases h
  · exact hrk x hxrk
  · exact hct x hxct
  · exact hpq x hxpq

private theorem sab_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    {bsSk pkBs : HwBytes} {sk : DY.Bytes}
    (hγpk : gamma interp S (gClean g) (DY.PQKem.kemPk sk) = pkBs)
    (hsk : SafeAndBytes interp S g pts master bsSk sk) :
    SafeAndBytes interp S g pts master pkBs (DY.PQKem.kemPk sk) := by
  refine ⟨hγpk, fun x hx => ?_⟩
  rw [gamma'_kemPk] at hx
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at hx
  exact hsk.2 x hx

private theorem sab_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hReal : RealPrimsMatch interp)
    {tag1 tag2 : Nat} {bsPk bsE ctBs ssBs : HwBytes} {pk e : DY.Bytes}
    (hpk : SafeAndBytes interp S g pts master bsPk pk)
    (he : SafeAndBytes interp S g pts master bsE e)
    (hpk1568 : bsPk.length = 1568) (he32 : bsE.length = 32)
    (hbEnc : kyber1024EncapsBounded defaultKyberFuel bsPk bsE = some (ctBs, ssBs))
    (hsh1 : tag1 ≠ 0 → (gamma' interp S (gClean g) (DY.PQKem.kemEncap pk e).1).shape =
      cleanShapeFn interp S g tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S (gClean g) (DY.PQKem.kemEncap pk e).2).shape =
      cleanShapeFn interp S g tag2)
    (hmem1 : mkAi tag1 ctBs ∈ master) (hmem2 : mkAi tag2 ssBs ∈ master) :
    SafeAndBytes interp S g pts master ctBs (DY.PQKem.kemEncap pk e).1 ∧
    SafeAndBytes interp S g pts master ssBs (DY.PQKem.kemEncap pk e).2 := by
  have hpk_len : (gamma interp S (gClean g) pk).length = 1568 := by rw [hpk.1]; exact hpk1568
  have he_len : (gamma interp S (gClean g) e).length = 32 := by rw [he.1]; exact he32
  have hb' : kyber1024EncapsBounded defaultKyberFuel (gamma interp S (gClean g) pk)
      (gamma interp S (gClean g) e) = some (ctBs, ssBs) := by rwa [hpk.1, he.1]
  have hk1 := gamma'_kemEncap_fst_real S (gClean g) hReal hpk_len he_len hb'
  have hk2 := gamma'_kemEncap_snd_real S (gClean g) hReal hpk_len he_len hb'
  refine ⟨⟨by unfold gamma; rw [hk1]; rfl, fun x hx => ?_⟩,
          ⟨by unfold gamma; rw [hk2]; rfl, fun x hx => ?_⟩⟩
  · rw [hk1] at hx
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxpk | hxe
    · exact Or.inr (Or.inr ⟨_, hmem1,
        ⟨rfl, fun _ => rfl, fun hnz => by have := hsh1 hnz; rw [hk1] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk.2 x hxpk
    · exact he.2 x hxe
  · rw [hk2] at hx
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxpk | hxe
    · exact Or.inr (Or.inr ⟨_, hmem2,
        ⟨rfl, fun _ => rfl, fun hnz => by have := hsh2 hnz; rw [hk2] at this; exact this,
         fun h => Bool.noConfusion h⟩⟩)
    · exact hpk.2 x hxpk
    · exact he.2 x hxe

private theorem sab_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsA bsP : HwBytes} {a p : DY.Bytes}
    (ha : SafeAndBytes interp S g pts master bsA a)
    (hp : SafeAndBytes interp S g pts master bsP p) :
    SafeAndBytes interp S g pts master (spqrInitFast bsA bsP) (DY.Spqr.spqrInit a p) := by
  have hsi := gamma'_spqrInit_real interp (gClean g) hSpqr a p
  refine ⟨by unfold gamma; rw [hsi]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, ha.1, hp.1], fun x hx => ?_⟩
  rw [hsi] at hx
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxa | hxp
  · exact ha.2 x hxa
  · exact hp.2 x hxp

private theorem sab_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsA bsP bsI : HwBytes} {a p i : DY.Bytes}
    (ha : SafeAndBytes interp S g pts master bsA a)
    (hp : SafeAndBytes interp S g pts master bsP p)
    (hi : SafeAndBytes interp S g pts master bsI i) :
    SafeAndBytes interp S g pts master
      (DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrChainKeyFast bsA bsP bsI))
      (DY.Spqr.spqrChainKey a p i) := by
  have hsc := gamma'_spqrChainKey_real interp (gClean g) hSpqr a p i
  refine ⟨by unfold gamma; rw [hsc]
             dsimp only [DY.Libsignal.Composed.Refinement.spqrKeyNode,
               DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, ← gamma, ha.1, hp.1, hi.1], fun x hx => ?_⟩
  rw [hsc] at hx
  simp only [DY.Libsignal.Composed.Refinement.spqrKeyNode,
    DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxa | hxp | hxi
  · exact ha.2 x hxa
  · exact hp.2 x hxp
  · exact hi.2 x hxi

private theorem sab_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hc : SafeAndBytes interp S g pts master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts master (spqrSendStateFast defaultKyberFuel bsSt bsC)
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S (gClean g) st)
      (gamma interp S (gClean g) c) = true := by rwa [hst.1, hc.1]
  have hss := gamma'_spqrSendState_real interp (gClean g) hSpqr hok'
  refine ⟨by unfold gamma; rw [hss]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, hst.1, hc.1], fun x hx => ?_⟩
  rw [hss] at hx
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrSendKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hc : SafeAndBytes interp S g pts master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts master
      (DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrSendKeyFast defaultKyberFuel bsSt bsC))
      (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S (gClean g) st)
      (gamma interp S (gClean g) c) = true := by rwa [hst.1, hc.1]
  have hsk := gamma'_spqrSendKey_real interp (gClean g) hSpqr hok'
  refine ⟨by unfold gamma; rw [hsk]
             dsimp only [DY.Libsignal.Composed.Refinement.spqrKeyNode,
               DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, hst.1, hc.1], fun x hx => ?_⟩
  rw [hsk] at hx
  simp only [DY.Libsignal.Composed.Refinement.spqrKeyNode,
    DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrSendMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hc : SafeAndBytes interp S g pts master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts master (spqrSendMsgFast defaultKyberFuel bsSt bsC)
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S (gClean g) st)
      (gamma interp S (gClean g) c) = true := by rwa [hst.1, hc.1]
  have hsm := gamma'_spqrSendMsg_real interp (gClean g) hSpqr hok'
  refine ⟨by unfold gamma; rw [hsm]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, hst.1, hc.1], fun x hx => ?_⟩
  rw [hsm] at hx
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrSendState_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hc : SafeAndBytes interp S g pts master bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState bsSt bsC = bsOut) :
    SafeAndBytes interp S g pts master bsOut
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hss : gamma' interp S (gClean g)
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S (gClean g) st, gamma' interp S (gClean g) c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S (gClean g))]
    dsimp only [concretizeSpqrSendState]
    exact congrArg (fun x => opaqueNode x [gamma' interp S (gClean g) st, gamma' interp S (gClean g) c])
      ((congrFun (congrFun hSpqr.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState
          (gamma interp S (gClean g) st) (gamma interp S (gClean g) c) = bsOut
        rw [hst.1, hc.1, hout]))
  refine ⟨by unfold gamma; rw [hss]; rfl, fun x hx => ?_⟩
  rw [hss] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrSendMsg_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hc : SafeAndBytes interp S g pts master bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg bsSt bsC = bsOut) :
    SafeAndBytes interp S g pts master bsOut
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hsm : gamma' interp S (gClean g)
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S (gClean g) st, gamma' interp S (gClean g) c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S (gClean g))]
    dsimp only [concretizeSpqrSendMsg]
    exact congrArg (fun x => opaqueNode x [gamma' interp S (gClean g) st, gamma' interp S (gClean g) c])
      ((congrFun (congrFun hSpqr.2.2.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg
          (gamma interp S (gClean g) st) (gamma interp S (gClean g) c) = bsOut
        rw [hst.1, hc.1, hout]))
  refine ⟨by unfold gamma; rw [hsm]; rfl, fun x hx => ?_⟩
  rw [hsm] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxc
  · exact hst.2 x hxst
  · exact hc.2 x hxc

private theorem sab_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsM : HwBytes} {st m : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hm : SafeAndBytes interp S g pts master bsM m)
    (hok : spqrRecvFuelOk defaultKyberFuel bsSt bsM = true) :
    SafeAndBytes interp S g pts master (spqrRecvStateFast defaultKyberFuel bsSt bsM)
      (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S (gClean g) st)
      (gamma interp S (gClean g) m) = true := by rwa [hst.1, hm.1]
  have hrs := gamma'_spqrRecvState_real interp (gClean g) hSpqr hok'
  refine ⟨by unfold gamma; rw [hrs]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode]
             rw [← gamma, ← gamma, hst.1, hm.1], fun x hx => ?_⟩
  rw [hrs] at hx
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hx
  rcases hx with hxst | hxm
  · exact hst.2 x hxst
  · exact hm.2 x hxm

private theorem gamma_spqrRecvKey_of_sab {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S)
    {bsSt bsM : HwBytes} {st m : DY.Bytes}
    (hst : SafeAndBytes interp S g pts master bsSt st)
    (hm : SafeAndBytes interp S g pts master bsM m)
    (hok : spqrRecvFuelOk defaultKyberFuel bsSt bsM = true) :
    gamma interp S (gClean g) (({ st := st, msg := m } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (spqrRecvKeyFast defaultKyberFuel bsSt bsM) := by
  have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S (gClean g) st)
      (gamma interp S (gClean g) m) = true := by rwa [hst.1, hm.1]
  have hrk := gamma'_spqrRecvKey_real interp (gClean g) hSpqr hok'
  unfold gamma; rw [hrk]
  dsimp only [DY.Libsignal.Composed.Refinement.spqrKeyNode,
    DY.Libsignal.Composed.Refinement.opaqueNode]
  rw [← gamma, ← gamma, hst.1, hm.1]

private theorem mem_csLits {c : CandEntry} (hc : c ∈ csLits) : c ∈ cleanMasterCs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hc))))

private theorem mem_csRands {c : CandEntry} (hc : c ∈ csRands) : c ∈ cleanMasterCs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hc))))

private theorem mem_csPksAndKem {c : CandEntry} (hc : c ∈ csPksAndKem) : c ∈ cleanMasterCs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hc)))

private theorem mem_csPqxdhAndChains {c : CandEntry} (hc : c ∈ csPqxdhAndChains) :
    c ∈ cleanMasterCs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))

private theorem mem_csSecrets {c : CandEntry} (hc : c ∈ csSecrets) : c ∈ cleanMasterCs :=
  List.mem_append_left _ (List.mem_append_right _ hc)

private theorem mem_csTrials {c : CandEntry} (hc : c ∈ csTrials) : c ∈ cleanMasterCs :=
  List.mem_append_right _ hc

private theorem mem_csSecrets_0 {c : CandEntry}
    (hc : c ∈ concatPrefixesCands secIkAPrefixesBs bs_ikASk) : c ∈ cleanMasterCs :=
  mem_csSecrets (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))

private theorem mem_csSecrets_1 {c : CandEntry}
    (hc : c ∈ concatPrefixesCands secIkBPrefixesBs bs_ikBSk) : c ∈ cleanMasterCs :=
  mem_csSecrets (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))

private theorem mem_csSecrets_2 {c : CandEntry}
    (hc : c ∈ concatPrefixesCands secSpkBPrefixesBs bs_spkBSk) : c ∈ cleanMasterCs :=
  mem_csSecrets (List.mem_append_left _ (List.mem_append_right _ hc))

private theorem mem_csSecrets_3 {c : CandEntry}
    (hc : c ∈ concatPrefixesCands secPqskBPrefixesBs bs_pqskB) : c ∈ cleanMasterCs :=
  mem_csSecrets (List.mem_append_right _ hc)

public theorem mem_tg36 {c : CandEntry}
    (hc : c ∈ trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hc))))))))

public theorem mem_tg45 {c : CandEntry}
    (hc : c ∈ trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hc))))))))

public theorem mem_tg60 {c : CandEntry}
    (hc : c ∈ trialGroupCands 60 64 bs_zero32 bs_seed2 bs_serIkA bs_serIkB bs_wire2) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hc)))))))

public theorem mem_tg66 {c : CandEntry}
    (hc : c ∈ trialGroupCands 66 70 bs_salt1 bs_seed2 bs_serIkA bs_serIkB bs_wire2) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))))

public theorem mem_tg72 {c : CandEntry}
    (hc : c ∈ trialGroupCands 72 76 bs_zero32 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hc)))))

public theorem mem_tg78 {c : CandEntry}
    (hc : c ∈ trialGroupCands 78 82 bs_salt1 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hc))))

public theorem mem_tg84 {c : CandEntry}
    (hc : c ∈ trialGroupCands 84 88 bs_salt2 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))

public theorem mem_tg90 {c : CandEntry}
    (hc : c ∈ trialGroupCands 90 94 bs_zero32 bs_seed1 bs_serIkA bs_serIkB bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_left _ (List.mem_append_right _ hc))

public theorem mem_tg96 {c : CandEntry}
    (hc : c ∈ trialGroupCands 96 100 bs_salt2 bs_seed1 bs_serIkA bs_serIkB bs_wire1) :
    c ∈ cleanMasterCs :=
  mem_csTrials (List.mem_append_right _ hc)

public theorem sab_trialGroup {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S g pts cleanMasterCs bsSalt salt)
    (hseed : SafeAndBytes interp S g pts cleanMasterCs bsSeed seed)
    (ha : SafeAndBytes interp S g pts cleanMasterCs bsA a)
    (hb : SafeAndBytes interp S g pts cleanMasterCs bsB b)
    (hw : SafeAndBytes interp S g pts cleanMasterCs bsW w)
    (ht0 : cleanTagTerm base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : cleanTagTerm (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : cleanTagTerm (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : cleanTagTerm (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (ht4 : cleanTagTerm macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : cleanTagTerm (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysCkBs bsSalt bsSeed)
      (trMsgKeys salt seed).cipherKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysMkBs bsSalt bsSeed)
      (trMsgKeys salt seed).macKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysIvBs bsSalt bsSeed)
      (trMsgKeys salt seed).iv ∧
    SafeAndBytes interp S g pts cleanMasterCs
      (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
      (computeMac (trMsgKeys salt seed).macKey a b w) := by
  have hsub' : ∀ c ∈
      [mkAi base (trMsgKeysPrkBs bsSalt bsSeed),
       mkAi (base + 1) (trMsgKeysCkBs bsSalt bsSeed),
       mkAi (base + 2) (trMsgKeysMkBs bsSalt bsSeed),
       mkAi (base + 3) (trMsgKeysIvBs bsSalt bsSeed),
       mkAi macBase (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW))),
       mkAi (macBase + 1) (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW),
       mkNai (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2),
       mkNai (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3),
       mkNai (bsB ++ bsW),
       mkNai (bsA ++ (bsB ++ bsW))], c ∈ cleanMasterCs := by
    intro c hc
    apply hsub
    simp only [trMsgKeysIvBs, trMsgKeysMkBs, trMsgKeysCkBs, trMsgKeysPrkBs, computeMacBs] at hc
    unfold trialGroupCands
    simpa only [forceListBV8_eq] using hc
  have hLbl : SafeAndBytes interp S g pts cleanMasterCs whisperMessageKeysBytes
      (lit "WhisperMessageKeys") :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 (litByte 1) :=
    sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S g pts cleanMasterCs bs_b2 (litByte 2) :=
    sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S g pts cleanMasterCs bs_b3 (litByte 3) :=
    sab_lit_short (by decide) rfl
  have hw1 : SafeAndBytes interp S g pts cleanMasterCs bs_wmk1
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) :=
    sab_concat bs_wmk1 hLbl hb1 (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hw2 : SafeAndBytes interp S g pts cleanMasterCs bs_wmk2
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) :=
    sab_concat bs_wmk2 hLbl hb2 (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hw3 : SafeAndBytes interp S g pts cleanMasterCs bs_wmk3
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) :=
    sab_concat bs_wmk3 hLbl hb3 (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 computeMac hmac
  dsimp only
  have hprk := sab_kdf (trMsgKeysPrkBs bsSalt bsSeed) hReal (tag := base) hsalt hseed
    (fun _ => by unfold cleanShapeFn; rw [ht0]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hck := sab_kdf (trMsgKeysCkBs bsSalt bsSeed) hReal (tag := base + 1) hprk hw1
    (fun _ => by unfold cleanShapeFn; rw [ht1]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hcc2 := sab_concat (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2) hck hw2
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmk := sab_kdf (trMsgKeysMkBs bsSalt bsSeed) hReal (tag := base + 2) hprk hcc2
    (fun _ => by unfold cleanShapeFn; rw [ht2]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hcc3 := sab_concat (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3) hmk hw3
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hiv := sab_kdf (trMsgKeysIvBs bsSalt bsSeed) hReal (tag := base + 3) hprk hcc3
    (fun _ => by unfold cleanShapeFn; rw [ht3]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hbw := sab_concat (bsB ++ bsW) hb hw
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have habw := sab_concat (bsA ++ (bsB ++ bsW)) ha hbw
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hfmac := sab_kdf (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW)))
    hReal (tag := macBase) hmk habw
    (fun _ => by unfold cleanShapeFn; rw [ht4]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmac := sab_trunc8 (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
    (tag := macBase + 1) hfmac
    (fun _ => by unfold cleanShapeFn; rw [ht5]; rfl)
    (hsub' _ (by simp only [List.mem_cons, true_or, or_true]))
  exact ⟨hck, hmk, hiv, hmac⟩

public noncomputable def spqrKeyC2TrialClean : DY.Bytes :=
  DY.Spqr.spqrChainKey oClean.keys.pqr
    (DY.Spqr.encodeSpqrDirectionParams .a2b) (DY.Spqr.encodeSpqrIndexTerm 2)

public structure CleanTmplBundle (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) : Prop where
  zero32 : SafeAndBytes interp S g pts cleanMasterCs bs_zero32 DY.Spqr.zeroKey
  ikASk : SafeAndBytes interp S g pts cleanMasterCs bs_ikASk ikASkClean
  ikBSk : SafeAndBytes interp S g pts cleanMasterCs bs_ikBSk ikBSkClean
  spkBSk : SafeAndBytes interp S g pts cleanMasterCs bs_spkBSk spkBSkClean
  pqskB : SafeAndBytes interp S g pts cleanMasterCs bs_pqskB pqskBClean
  spkBPk : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 33) spkBPkClean
  serIkA : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 28) stA0Clean.myIk
  serIkB : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 31) stA0Clean.peerIk
  ek : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 68) oClean.ek
  ct : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 70) oClean.ct
  keysRk : SafeAndBytes interp S g pts cleanMasterCs bs_keysRk oClean.keys.rk
  keysCk : SafeAndBytes interp S g pts cleanMasterCs bs_keysCk oClean.keys.ck
  keysPqr : SafeAndBytes interp S g pts cleanMasterCs bs_keysPqr oClean.keys.pqr
  dhsASk : SafeAndBytes interp S g pts cleanMasterCs bs_dhsASk stA0Clean.dhs
  dhsAPk : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 73) (DY.DiffieHellman.dhPk stA0Clean.dhs)
  stA0Rk : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Rk stA0Clean.rk
  stA0Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Cks stA0Clean.cks
  stA0Sid : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Sid stA0Clean.sid
  spqrA0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA0 stA0Clean.spqr
  spqrA1 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA1 (spqrA1Clean 64)
  salt1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 21) (salt1Clean 64)
  pqm1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 22) (pqm1Clean 64)
  spqrA2 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA2 (spqrA2Clean 64 64)
  salt2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 23) (salt2Clean 64 64)
  pqm2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 24) (pqm2Clean 64 64)
  seed1 : SafeAndBytes interp S g pts cleanMasterCs bs_seed1 (kdfCk stA0Clean.cks).2
  stA1Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA1Cks (stA1Clean 64).cks
  ct1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 105) (msg1Clean 64).ciphertext
  wire1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 106) (msg1Clean 64).wire
  mac1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 110) (msg1Clean 64).mac
  m1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 111) (m1Clean 64)
  seed2 : SafeAndBytes interp S g pts cleanMasterCs bs_seed2 (kdfCk (stA1Clean 64).cks).2
  stA2Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA2Cks (stA2Clean 64 64).cks
  ct2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 120) (msg2Clean 64 64).ciphertext
  wire2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 121) (msg2Clean 64 64).wire
  mac2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 125) (msg2Clean 64 64).mac
  m2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 126) (m2Clean 64 64)
  dhsBSk : SafeAndBytes interp S g pts cleanMasterCs bs_dhsBSk dhsBClean
  rkB3 : SafeAndBytes interp S g pts cleanMasterCs bs_rkB3 rkB3Clean
  cksB3 : SafeAndBytes interp S g pts cleanMasterCs bs_cksB3 cksB3Clean
  spqrB0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB0 spqrB0Clean
  spqrB3 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB3 (spqrB3Clean 64 64)
  spqrKeyB3 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 23) spqrKeyC2TrialClean
  spqrB4 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB4 (spqrB4Clean 64 64)
  selfARk : SafeAndBytes interp S g pts cleanMasterCs bs_selfARk
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1
  selfACkr : SafeAndBytes interp S g pts cleanMasterCs bs_selfACkr
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2
  selfASeed : SafeAndBytes interp S g pts cleanMasterCs bs_selfASeed
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2
  selfACk1 : SafeAndBytes interp S g pts cleanMasterCs bs_selfACk1
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1
  pt1 : SafeAndBytes interp S g pts cleanMasterCs bs_pt1 (randTerm 31 32)
  pt2 : SafeAndBytes interp S g pts cleanMasterCs bs_pt2 (randTerm 38 32)
  spqrRecvKey_A0 :
    gamma interp S (gClean g)
      (({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      lit_saltB2A1
  spqrRecvKey_A1 :
    gamma interp S (gClean g)
      (({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      lit_saltB2A1
  spqrRecvKey_A2 :
    gamma interp S (gClean g)
      (({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      lit_saltB2A1
  spqrRecvKey_B3 :
    gamma interp S (gClean g)
      (({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      dagBytes 21
  spqrRecvKey_B4 :
    gamma interp S (gClean g)
      (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      dagBytes 21 ∨
    gamma interp S (gClean g)
      (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      bs_zero32

private theorem rand_shape_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {tag ts sz : Nat} (hsz : sz ≠ 0) (ht : cleanTagTerm tag = randTerm ts sz) :
    tag ≠ 0 → randTerm ts sz = cleanShapeFn interp S g tag := by
  intro _
  unfold cleanShapeFn
  rw [ht, gamma'_randTerm_nz interp S (gClean g) hsz]
  rfl

public theorem cleanTmplBundle_of_fits {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt1_mem : randTerm 31 32 ∈ pts) (hpt2_mem : randTerm 38 32 ∈ pts) :
    CleanTmplBundle interp S g pts := by
  obtain ⟨hp_spkB, hp_ek, hp_dhsA, hp_serA, hp_serB, hp_m1ck32, hp_m1iv16, hp_ct1, hp_w1,
          hp_mac1, hp_m1, hp_m2ck32, hp_m2iv16, hp_ct2, hp_w2, hp_mac2, hp_m2, _⟩ :=
    allCleanBytePins_props
  obtain ⟨hs_fA0, hs_k1, hs_m1, hs_fA1, hs_k2, hs_m2, hs_ckB3, hs_fB0, hs_fB3,
          hs_fRkA0, hs_rkA0, hs_fRkA1, hs_rkA1, hs_fRkA2, hs_rkA2, hs_rkB3, hs_fRkB4, hs_rkB4⟩ :=
    allSpqrChecks_props
  have hc' := ghostAndSemMatchSetup_gClean_real hp hsetup
  obtain ⟨hf0, hf5, hf10, _, hf16, _⟩ := secretBytes_at_of_fits hp
  have hmemR : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)],
      p ∈ setupRandomsAt r := by
    intro p hp0; rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq]
  have hγ_0 : gamma interp S (gClean g) (randTerm 0 32) = bs_ikASk := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), hc'.1 (0, 32) (hmemR _ (by simp)), hf0]; rfl
  have hγ_5 : gamma interp S (gClean g) (randTerm 5 32) = bs_ikBSk := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), hc'.1 (5, 32) (hmemR _ (by simp)), hf5]; rfl
  have hγ_10 : gamma interp S (gClean g) (randTerm 10 32) = bs_spkBSk := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), hc'.1 (10, 32) (hmemR _ (by simp)), hf10]; rfl
  have hγ_16 : gamma interp S (gClean g) (randTerm 16 64) = bs_pqskB := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), hc'.1 (16, 64) (hmemR _ (by simp)), hf16]; rfl
  have hikASk := sab_rand (pts := pts) (tag := 1) (isPt := false) (by decide) hγ_0
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hikBSk := sab_rand (pts := pts) (tag := 2) (isPt := false) (by decide) hγ_5
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hspkBSk := sab_rand (pts := pts) (tag := 3) (isPt := false) (by decide) hγ_10
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hpqskB := sab_rand (pts := pts) (tag := 4) (isPt := false) (by decide) hγ_16
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hekSk := sab_rand (pts := pts) (bs := bs_ekSk) (tag := 5) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hkybEnt := sab_rand (pts := pts) (bs := bs_kyberEnt) (tag := 6) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hdhsASk0 := sab_rand (pts := pts) (bs := bs_dhsASk) (tag := 7) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hcoins1 := sab_rand (pts := pts) (bs := bs_coins1) (tag := 8) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hcoins2 := sab_rand (pts := pts) (bs := bs_coins2) (tag := 9) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hdhsBSk := sab_rand (pts := pts) (bs := bs_dhsBSk) (tag := 10) (isPt := false) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun h => Bool.noConfusion h)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hpt1 := sab_rand (bs := bs_pt1) (tag := 11) (isPt := true) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun _ => hpt1_mem)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hpt2 := sab_rand (bs := bs_pt2) (tag := 12) (isPt := true) (by decide)
    ((gamma_randTerm_nz interp S (gClean g) (by decide)).trans rfl)
    (rand_shape_eq interp S g (by decide) rfl) (fun _ => hpt2_mem)
    (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 (litByte 1) :=
    sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S g pts cleanMasterCs bs_b2 (litByte 2) :=
    sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S g pts cleanMasterCs bs_b3 (litByte 3) :=
    sab_lit_short (by decide) rfl
  have hb5 : SafeAndBytes interp S g pts cleanMasterCs bs_b5 (litByte 5) :=
    sab_lit_short (by decide) rfl
  have hzero32 : SafeAndBytes interp S g pts cleanMasterCs bs_zero32 DY.Spqr.zeroKey :=
    sab_lit (by decide +kernel)
      (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hdisc : SafeAndBytes interp S g pts cleanMasterCs bs_disc dagT_6 :=
    sab_lit (by decide +kernel)
      (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpqLbl : SafeAndBytes interp S g pts cleanMasterCs pqxdhLabelBytes dagT_8 :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwrLbl : SafeAndBytes interp S g pts cleanMasterCs whisperRatchetBytes
      (lit "WhisperRatchet") :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hikAPk := sab_dhPk bs_ikAPk hReal (tag := 13) hikASk (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hikBPk := sab_dhPk bs_ikBPk hReal (tag := 14) hikBSk (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hspkBPk_raw := sab_dhPk bs_spkBPk hReal (tag := 15) hspkBSk (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hspkBPk := sab_congr_bs hspkBPk_raw hp_spkB
  have hekPk0 := sab_dhPk bs_ekPk hReal (tag := 16) hekSk (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhsAPk0 := sab_dhPk bs_dhsAPk hReal (tag := 17) hdhsASk0 (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhsBPk := sab_dhPk bs_dhsBPk hReal (tag := 18) hdhsBSk (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hpqpk_γ := (spkSig_pqpk_gamma_of_fits_real hp hsetup).2.1
  have hpqpkB := sab_kemPk hpqpk_γ hpqskB
  have hlen := setupTrace_r0_len
  have ho_ek_eq : oClean.ek = DY.DiffieHellman.dhPk (randTerm 22 32) := by
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
    dsimp only; rw [hlen]; rfl
  have ho_ct_eq : oClean.ct = (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).1 := by
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
    dsimp only; rw [hlen]; rfl
  have hek := sab_congr_term (sab_congr_bs hekPk0 hp_ek) ho_ek_eq
  obtain ⟨hkemCt0, hkemSs⟩ := sab_kemEncap hReal (tag1 := 19) (tag2 := 20)
    hpqpkB hkybEnt (by decide +kernel) (by decide +kernel) kyber_clean_enc
    (fun _ => rfl) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hct := sab_congr_term hkemCt0 ho_ct_eq
  have hdh1 := sab_agree bs_dh1 hc hReal (tag := 21) hikASk hspkBSk hikAPk hspkBPk_raw
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdh2 := sab_agree bs_dh2 hc hReal (tag := 22) hekSk hikBSk hekPk0 hikBPk
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdh3 := sab_agree bs_dh3 hc hReal (tag := 23) hekSk hspkBSk hekPk0 hspkBPk_raw
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hpqIkm3 := sab_concat bs_pqIkm3 hdh3 hkemSs
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqIkm2 := sab_concat bs_pqIkm2 hdh2 hpqIkm3
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqIkm1 := sab_concat bs_pqIkm1 hdh1 hpqIkm2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqIkm := sab_concat bs_pqIkm hdisc hpqIkm1
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqPrk := sab_kdf bs_pqPrk hReal (tag := 27) hzero32 hpqIkm (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpq1 := sab_concat bs_pq1 hpqLbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpq2 := sab_concat bs_pq2 hpqLbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpq3 := sab_concat bs_pq3 hpqLbl hb3
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hkeysRk0 := sab_kdf bs_keysRk hReal (tag := 28) hpqPrk hpq1 (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysC2 := sab_concat bs_keysC2 hkeysRk0 hpq2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysCk0 := sab_kdf bs_keysCk hReal (tag := 29) hpqPrk hkeysC2 (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysC3 := sab_concat bs_keysC3 hkeysCk0 hpq3
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysPqr0 := sab_kdf bs_keysPqr hReal (tag := 30) hpqPrk hkeysC3 (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have ho_rk_eq : oClean.keys.rk = cleanTagTerm 28 := by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm
    dsimp only; rw [hlen]; rfl
  have ho_ck_eq : oClean.keys.ck = cleanTagTerm 29 := by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm
    dsimp only; rw [hlen]; rfl
  have ho_pqr_eq : oClean.keys.pqr = cleanTagTerm 30 := by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm
    dsimp only; rw [hlen]; rfl
  have hkeysRk := sab_congr_term hkeysRk0 ho_rk_eq
  have hkeysCk := sab_congr_term hkeysCk0 ho_ck_eq
  have hkeysPqr := sab_congr_term hkeysPqr0 ho_pqr_eq
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by
    unfold stA0Clean localAliceStartState; dsimp only; rw [hlen]
  have hdhsASk := sab_congr_term hdhsASk0 hdhsA_eq
  have hdhsAPk_raw := sab_congr_term hdhsAPk0 (congrArg DY.DiffieHellman.dhPk hdhsA_eq)
  have hdhsAPk := sab_congr_bs hdhsAPk_raw hp_dhsA
  have hserIkA_raw : SafeAndBytes interp S g pts cleanMasterCs bs_serIkA stA0Clean.myIk :=
    sab_concat bs_serIkA hb5 hikAPk
      (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hserIkB_raw : SafeAndBytes interp S g pts cleanMasterCs bs_serIkB stA0Clean.peerIk :=
    sab_concat bs_serIkB hb5 hikBPk
      (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hserIkA := sab_congr_bs hserIkA_raw hp_serA
  have hserIkB := sab_congr_bs hserIkB_raw hp_serB
  have hdhInit := sab_agree bs_dhInit hc hReal (tag := 24) hdhsASk0 hspkBSk hdhsAPk0 hspkBPk_raw
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hwr1 := sab_concat bs_wr1 hwrLbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwr2 := sab_concat bs_wr2 hwrLbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hstA0_rk_eq : stA0Clean.rk = cleanTagTerm 32 := by
    unfold stA0Clean localAliceStartState oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm
    dsimp only; rw [hlen]; rfl
  have hstA0_cks_eq : stA0Clean.cks = cleanTagTerm 33 := by
    unfold stA0Clean localAliceStartState oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm
    dsimp only; rw [hlen]; rfl
  have hstA0Prk := sab_kdf bs_stA0Prk hReal (tag := 31) hkeysRk0 hdhInit (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Rk0 := sab_kdf bs_stA0Rk hReal (tag := 32) hstA0Prk hwr1 (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0C2 := sab_concat bs_stA0C2 hstA0Rk0 hwr2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Cks0 := sab_kdf bs_stA0Cks hReal (tag := 33) hstA0Prk hstA0C2 (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Rk := sab_congr_term hstA0Rk0 hstA0_rk_eq
  have hstA0Cks := sab_congr_term hstA0Cks0 hstA0_cks_eq
  have hstA0Sid : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Sid stA0Clean.sid :=
    sab_concat bs_stA0Sid hdhsAPk_raw hkeysRk
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hspA2B : SafeAndBytes interp S g pts cleanMasterCs spqrA2BBytes spqrA2B :=
    sab_lit (by decide +kernel) (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hspB2A : SafeAndBytes interp S g pts cleanMasterCs spqrB2ABytes spqrB2A :=
    sab_lit (by decide +kernel) (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hspIdx1 : SafeAndBytes interp S g pts cleanMasterCs spqrIdx1Bytes
      (DY.Spqr.encodeSpqrIndexTerm 1) :=
    sab_lit (by decide +kernel) (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hspIdx2 : SafeAndBytes interp S g pts cleanMasterCs spqrIdx2Bytes
      (DY.Spqr.encodeSpqrIndexTerm 2) :=
    sab_lit (by decide +kernel) (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hsalt1_eq : salt1Clean 64 =
      DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    unfold salt1Clean DY.Spqr.spqrSend stA0Clean localAliceStartState
    dsimp only [DY.Spqr.spqrInit]
    rw [DY.BytesView.view_pack]
  have hsalt2_eq : salt2Clean 64 64 =
      (({ st := spqrA1Clean 64, coins := coins2Clean 64 } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
    unfold salt2Clean DY.Spqr.spqrSend spqrA1Clean
    dsimp only [DY.Spqr.spqrSend]
    rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]
  have hspqrA0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA0 stA0Clean.spqr :=
    sab_spqrInit hSpqr hkeysPqr hspA2B
  have hspqrA1 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA1 (spqrA1Clean 64) :=
    sab_spqrSendState_direct hSpqr hspqrA0 hcoins1 hs_fA0
  have hsalt1 := sab_congr_term
    (sab_congr_bs (sab_spqrChainKey hSpqr hkeysPqr hspA2B hspIdx1) hs_k1) hsalt1_eq
  have hpqm1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 22) (pqm1Clean 64) :=
    sab_spqrSendMsg_direct hSpqr hspqrA0 hcoins1 hs_m1
  have hspqrA2 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA2 (spqrA2Clean 64 64) :=
    sab_spqrSendState hSpqr hspqrA1 hcoins2 hs_fA1
  have hsalt2 := sab_congr_term
    (sab_congr_bs (sab_spqrSendKey hSpqr hspqrA1 hcoins2 hs_fA1) hs_k2) hsalt2_eq
  have hpqm2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 24) (pqm2Clean 64 64) :=
    sab_congr_bs (sab_spqrSendMsg hSpqr hspqrA1 hcoins2 hs_fA1) hs_m2
  have hseed1 : SafeAndBytes interp S g pts cleanMasterCs bs_seed1 (kdfCk stA0Clean.cks).2 :=
    sab_kdf bs_seed1 hReal (tag := 34) hstA0Cks hb1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA1Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA1Cks (stA1Clean 64).cks :=
    sab_kdf bs_stA1Cks hReal (tag := 35) hstA0Cks hb2 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  -- Message 1 (`base = 36`, `macBase = 41`)
  have hwmkLbl : SafeAndBytes interp S g pts cleanMasterCs whisperMessageKeysBytes
      (lit "WhisperMessageKeys") :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwmk1 := sab_concat bs_wmk1 hwmkLbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwmk2 := sab_concat bs_wmk2 hwmkLbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwmk3 := sab_concat bs_wmk3 hwmkLbl hb3
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hsub36 : ∀ c ∈ trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1,
      c ∈ cleanMasterCs := fun _ => mem_tg36
  have hsub36' : ∀ c ∈
      [mkAi 36 (trMsgKeysPrkBs bs_salt1 bs_seed1),
       mkAi 37 bs_m1Ck, mkAi 38 bs_m1Mk, mkAi 39 bs_m1Iv,
       mkAi 41 (hmacSha256Fast bs_m1Mk (bs_serIkA ++ (bs_serIkB ++ bs_wire1))),
       mkAi 42 bs_mac1,
       mkNai (bs_m1Ck ++ bs_wmk2), mkNai (bs_m1Mk ++ bs_wmk3),
       mkNai (bs_serIkB ++ bs_wire1), mkNai (bs_serIkA ++ (bs_serIkB ++ bs_wire1))],
      c ∈ cleanMasterCs := by
    intro c hcm; apply hsub36
    simp only [bs_m1Ck, bs_m1Mk, bs_m1Iv, bs_mac1, trMsgKeysIvBs, trMsgKeysMkBs,
      trMsgKeysCkBs, trMsgKeysPrkBs, computeMacBs] at hcm
    unfold trialGroupCands
    simpa only [forceListBV8_eq] using hcm
  have hm1Prk := sab_kdf (trMsgKeysPrkBs bs_salt1 bs_seed1) hReal (tag := 36) hsalt1 hseed1 (fun _ => rfl)
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Ck : SafeAndBytes interp S g pts cleanMasterCs bs_m1Ck
      (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).cipherKey :=
    sab_kdf bs_m1Ck hReal (tag := 37) hm1Prk hwmk1 (fun _ => rfl)
      (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Cc2 := sab_concat (bs_m1Ck ++ bs_wmk2) hm1Ck hwmk2
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Mk : SafeAndBytes interp S g pts cleanMasterCs bs_m1Mk
      (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).macKey :=
    sab_kdf bs_m1Mk hReal (tag := 38) hm1Prk hm1Cc2 (fun _ => rfl)
      (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Cc3 := sab_concat (bs_m1Mk ++ bs_wmk3) hm1Mk hwmk3
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Iv : SafeAndBytes interp S g pts cleanMasterCs bs_m1Iv
      (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).iv :=
    sab_kdf bs_m1Iv hReal (tag := 39) hm1Prk hm1Cc3 (fun _ => rfl)
      (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hct1_raw : SafeAndBytes interp S g pts cleanMasterCs bs_ct1 (msg1Clean 64).ciphertext :=
    sab_symEnc bs_ct1 hReal (tag := 40) hm1Ck hm1Iv hpt1 hp_m1ck32 hp_m1iv16 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hct1 := sab_congr_bs hct1_raw hp_ct1
  have hγ_wire1 : gamma interp S (gClean g) (msg1Clean 64).wire = dagBytes 106 := by
    change gamma interp S (gClean g)
      (DY.TrWire.trWireMsg messageVersion (DY.DiffieHellman.dhPk stA0Clean.dhs) 0 0
        (msg1Clean 64).ciphertext (pqm1Clean 64) DY.TrWire.canonicalVariation) = dagBytes 106
    unfold gamma
    rw [gamma'_trWireMsg]
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    change trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat,
        ratchetKey := gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs),
        counter := 0, previousCounter := 0,
        ciphertext := gamma interp S (gClean g) (msg1Clean 64).ciphertext }
      (gamma interp S (gClean g) (pqm1Clean 64)) = dagBytes 106
    rw [hdhsAPk.1, hct1.1, hpqm1.1]
    exact hp_w1
  have hwire1 : SafeAndBytes interp S g pts cleanMasterCs bs_wire1 (msg1Clean 64).wire :=
    sab_trWire hγ_wire1 hdhsAPk.2 hct1.2 hpqm1.2
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hm1Bw := sab_concat (bs_serIkB ++ bs_wire1) hserIkB_raw hwire1
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Abw := sab_concat (bs_serIkA ++ (bs_serIkB ++ bs_wire1)) hserIkA_raw hm1Bw
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm1Fmac := sab_kdf (hmacSha256Fast bs_m1Mk (bs_serIkA ++ (bs_serIkB ++ bs_wire1)))
    hReal (tag := 41) hm1Mk hm1Abw (fun _ => rfl)
    (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmac1_raw : SafeAndBytes interp S g pts cleanMasterCs bs_mac1 (msg1Clean 64).mac :=
    sab_trunc8 bs_mac1 (tag := 42) hm1Fmac (fun _ => rfl)
      (hsub36' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmac1 := sab_congr_bs hmac1_raw hp_mac1
  have hm1_raw : SafeAndBytes interp S g pts cleanMasterCs bs_m1 (m1Clean 64) :=
    sab_concat bs_m1 hwire1 hmac1_raw
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hm1 := sab_congr_bs hm1_raw hp_m1
  -- Message 2 (`base = 45`, `macBase = 50`)
  have hseed2 : SafeAndBytes interp S g pts cleanMasterCs bs_seed2
      (kdfCk (stA1Clean 64).cks).2 :=
    sab_kdf bs_seed2 hReal (tag := 43) hstA1Cks hb1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA2Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA2Cks
      (stA2Clean 64 64).cks :=
    sab_kdf bs_stA2Cks hReal (tag := 44) hstA1Cks hb2 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hsub45 : ∀ c ∈ trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2,
      c ∈ cleanMasterCs := fun _ => mem_tg45
  have hsub45' : ∀ c ∈
      [mkAi 45 (trMsgKeysPrkBs bs_salt2 bs_seed2),
       mkAi 46 bs_m2Ck, mkAi 47 bs_m2Mk, mkAi 48 bs_m2Iv,
       mkAi 50 (hmacSha256Fast bs_m2Mk (bs_serIkA ++ (bs_serIkB ++ bs_wire2))),
       mkAi 51 bs_mac2,
       mkNai (bs_m2Ck ++ bs_wmk2), mkNai (bs_m2Mk ++ bs_wmk3),
       mkNai (bs_serIkB ++ bs_wire2), mkNai (bs_serIkA ++ (bs_serIkB ++ bs_wire2))],
      c ∈ cleanMasterCs := by
    intro c hcm; apply hsub45
    simp only [bs_m2Ck, bs_m2Mk, bs_m2Iv, bs_mac2, trMsgKeysIvBs, trMsgKeysMkBs,
      trMsgKeysCkBs, trMsgKeysPrkBs, computeMacBs] at hcm
    unfold trialGroupCands
    simpa only [forceListBV8_eq] using hcm
  have hm2Prk := sab_kdf (trMsgKeysPrkBs bs_salt2 bs_seed2) hReal (tag := 45) hsalt2 hseed2 (fun _ => rfl)
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Ck : SafeAndBytes interp S g pts cleanMasterCs bs_m2Ck
      (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).cipherKey :=
    sab_kdf bs_m2Ck hReal (tag := 46) hm2Prk hwmk1 (fun _ => rfl)
      (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Cc2 := sab_concat (bs_m2Ck ++ bs_wmk2) hm2Ck hwmk2
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Mk : SafeAndBytes interp S g pts cleanMasterCs bs_m2Mk
      (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).macKey :=
    sab_kdf bs_m2Mk hReal (tag := 47) hm2Prk hm2Cc2 (fun _ => rfl)
      (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Cc3 := sab_concat (bs_m2Mk ++ bs_wmk3) hm2Mk hwmk3
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Iv : SafeAndBytes interp S g pts cleanMasterCs bs_m2Iv
      (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).iv :=
    sab_kdf bs_m2Iv hReal (tag := 48) hm2Prk hm2Cc3 (fun _ => rfl)
      (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hct2_raw : SafeAndBytes interp S g pts cleanMasterCs bs_ct2 (msg2Clean 64 64).ciphertext :=
    sab_symEnc bs_ct2 hReal (tag := 49) hm2Ck hm2Iv hpt2 hp_m2ck32 hp_m2iv16 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hct2 := sab_congr_bs hct2_raw hp_ct2
  have hγ_wire2 : gamma interp S (gClean g) (msg2Clean 64 64).wire = dagBytes 121 := by
    change gamma interp S (gClean g)
      (DY.TrWire.trWireMsg messageVersion (DY.DiffieHellman.dhPk stA0Clean.dhs) 1 0
        (msg2Clean 64 64).ciphertext (pqm2Clean 64 64) DY.TrWire.canonicalVariation) = dagBytes 121
    unfold gamma
    rw [gamma'_trWireMsg]
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    change trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat,
        ratchetKey := gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs),
        counter := 1, previousCounter := 0,
        ciphertext := gamma interp S (gClean g) (msg2Clean 64 64).ciphertext }
      (gamma interp S (gClean g) (pqm2Clean 64 64)) = dagBytes 121
    rw [hdhsAPk.1, hct2.1, hpqm2.1]
    exact hp_w2
  have hwire2 : SafeAndBytes interp S g pts cleanMasterCs bs_wire2 (msg2Clean 64 64).wire :=
    sab_trWire hγ_wire2 hdhsAPk.2 hct2.2 hpqm2.2
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hm2Bw := sab_concat (bs_serIkB ++ bs_wire2) hserIkB_raw hwire2
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Abw := sab_concat (bs_serIkA ++ (bs_serIkB ++ bs_wire2)) hserIkA_raw hm2Bw
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hm2Fmac := sab_kdf (hmacSha256Fast bs_m2Mk (bs_serIkA ++ (bs_serIkB ++ bs_wire2)))
    hReal (tag := 50) hm2Mk hm2Abw (fun _ => rfl)
    (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmac2_raw : SafeAndBytes interp S g pts cleanMasterCs bs_mac2 (msg2Clean 64 64).mac :=
    sab_trunc8 bs_mac2 (tag := 51) hm2Fmac (fun _ => rfl)
      (hsub45' _ (by simp only [List.mem_cons, true_or, or_true]))
  have hmac2 := sab_congr_bs hmac2_raw hp_mac2
  have hm2_raw : SafeAndBytes interp S g pts cleanMasterCs bs_m2 (m2Clean 64 64) :=
    sab_concat bs_m2 hwire2 hmac2_raw
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hm2 := sab_congr_bs hm2_raw hp_m2
  -- Bob ratchet & SPQR
  have hdhBob0 := sab_agree bs_dhBob hc hReal (tag := 25) hdhsBSk hdhsASk0 hdhsBPk hdhsAPk0
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhBob : SafeAndBytes interp S g pts cleanMasterCs bs_dhBob
      (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) dhsBClean) := by
    rw [hdhsA_eq]; exact hdhBob0
  have hstBPrk := sab_kdf bs_stBPrk hReal (tag := 52) hstA0Rk hdhBob
    (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hrkB3 : SafeAndBytes interp S g pts cleanMasterCs bs_rkB3 rkB3Clean :=
    sab_kdf bs_rkB3 hReal (tag := 53) hstBPrk hwr1
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstBC2 := sab_concat bs_stBC2 hrkB3 hwr2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hcksB3 : SafeAndBytes interp S g pts cleanMasterCs bs_cksB3 cksB3Clean :=
    sab_kdf bs_cksB3 hReal (tag := 54) hstBPrk hstBC2
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hspqrB0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB0 spqrB0Clean :=
    sab_spqrInit hSpqr hkeysPqr hspB2A
  have hspqrB3 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB3 (spqrB3Clean 64 64) :=
    sab_spqrRecvState hSpqr hspqrB0 hpqm2 hs_fB0
  have hspqrKeyB3 := sab_congr_bs (sab_spqrChainKey hSpqr hkeysPqr hspA2B hspIdx2) hs_ckB3
  have hspqrB4 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB4 (spqrB4Clean 64 64) :=
    sab_spqrRecvState hSpqr hspqrB3 hpqm1 hs_fB3
  -- Alice self-ratchet
  have hdhSelfA0 := sab_agree bs_dhSelfA hc hReal (tag := 26) hdhsASk0 hdhsASk0 hdhsAPk0 hdhsAPk0
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhSelfA : SafeAndBytes interp S g pts cleanMasterCs bs_dhSelfA
      (DY.X25519.agree (msg1Clean 64).ratchetKey stA0Clean.dhs) := by
    change SafeAndBytes _ _ _ _ _ bs_dhSelfA
      (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs)
    rw [hdhsA_eq]; exact hdhSelfA0
  have hselfAPrk := sab_kdf bs_selfAPrk hReal (tag := 55) hstA0Rk hdhSelfA
    (fun _ => by
      unfold cleanShapeFn cleanTagTerm; dsimp only
      change (gamma' interp S (gClean g) (DY.KdfExtract.kdfExtract stA0Clean.rk
        (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs))).shape = _
      rw [hdhsA_eq]; rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hselfARk : SafeAndBytes interp S g pts cleanMasterCs bs_selfARk
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 :=
    sab_kdf bs_selfARk hReal (tag := 56) hselfAPrk hwr1
      (fun _ => by
        unfold cleanShapeFn cleanTagTerm; dsimp only
        change (gamma' interp S (gClean g) (createChain stA0Clean.rk
          (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs).1).shape = _
        rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hselfAC2 := sab_concat bs_selfAC2 hselfARk hwr2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hselfACkr : SafeAndBytes interp S g pts cleanMasterCs bs_selfACkr
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 :=
    sab_kdf bs_selfACkr hReal (tag := 57) hselfAPrk hselfAC2
      (fun _ => by
        unfold cleanShapeFn cleanTagTerm; dsimp only
        change (gamma' interp S (gClean g) (createChain stA0Clean.rk
          (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs).2).shape = _
        rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hselfASeed : SafeAndBytes interp S g pts cleanMasterCs bs_selfASeed
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 :=
    sab_kdf bs_selfASeed hReal (tag := 58) hselfACkr hb1
      (fun _ => by
        unfold cleanShapeFn cleanTagTerm; dsimp only
        change (gamma' interp S (gClean g) (kdfCk (createChain stA0Clean.rk
          (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs).2).2).shape = _
        rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hselfACk1 : SafeAndBytes interp S g pts cleanMasterCs bs_selfACk1
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 :=
    sab_kdf bs_selfACk1 hReal (tag := 59) hselfACkr hb2
      (fun _ => by
        unfold cleanShapeFn cleanTagTerm; dsimp only
        change (gamma' interp S (gClean g) (kdfCk (createChain stA0Clean.rk
          (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs).2).1).shape = _
        rw [hdhsA_eq]; rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  -- SPQR `RecvKey` evaluations on `pqm1Clean 64`
  have hrk_A0 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA0 hpqm1 hs_fRkA0).trans hs_rkA0
  have hrk_A1 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA1 hpqm1 hs_fRkA1).trans hs_rkA1
  have hrk_A2 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA2 hpqm1 hs_fRkA2).trans hs_rkA2
  have hrk_B3 := (gamma_spqrRecvKey_of_sab hSpqr hspqrB3 hpqm1 hs_fB3).trans hs_rkB3
  have hrk_B4_raw := gamma_spqrRecvKey_of_sab hSpqr hspqrB4 hpqm1 hs_fRkB4
  have hrk_B4 :
      gamma interp S (gClean g)
        (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        dagBytes 21 ∨
      gamma interp S (gClean g)
        (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        bs_zero32 := by
    rcases hs_rkB4 with h1 | h2
    · exact Or.inl (hrk_B4_raw.trans h1)
    · exact Or.inr (hrk_B4_raw.trans h2)
  exact
    { zero32 := hzero32, ikASk := hikASk, ikBSk := hikBSk, spkBSk := hspkBSk, pqskB := hpqskB,
      spkBPk := hspkBPk, serIkA := hserIkA, serIkB := hserIkB, ek := hek, ct := hct,
      keysRk := hkeysRk, keysCk := hkeysCk, keysPqr := hkeysPqr, dhsASk := hdhsASk,
      dhsAPk := hdhsAPk, stA0Rk := hstA0Rk, stA0Cks := hstA0Cks, stA0Sid := hstA0Sid,
      spqrA0 := hspqrA0, spqrA1 := hspqrA1, salt1 := hsalt1, pqm1 := hpqm1,
      spqrA2 := hspqrA2, salt2 := hsalt2, pqm2 := hpqm2, seed1 := hseed1, stA1Cks := hstA1Cks,
      ct1 := hct1, wire1 := hwire1, mac1 := hmac1, m1 := hm1, seed2 := hseed2,
      stA2Cks := hstA2Cks, ct2 := hct2, wire2 := hwire2, mac2 := hmac2, m2 := hm2,
      dhsBSk := hdhsBSk, rkB3 := hrkB3, cksB3 := hcksB3, spqrB0 := hspqrB0,
      spqrB3 := hspqrB3, spqrKeyB3 := hspqrKeyB3, spqrB4 := hspqrB4,
      selfARk := hselfARk, selfACkr := hselfACkr, selfASeed := hselfASeed,
      selfACk1 := hselfACk1, pt1 := hpt1, pt2 := hpt2,
      spqrRecvKey_A0 := hrk_A0, spqrRecvKey_A1 := hrk_A1, spqrRecvKey_A2 := hrk_A2,
      spqrRecvKey_B3 := hrk_B3, spqrRecvKey_B4 := hrk_B4 }

public theorem safeMemoReal_storedSecrets_tr3Clean {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hb : CleanTmplBundle interp S g pts) :
    ∀ u ∈ storedSecrets (tr3Clean 64 64),
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs u := by
  rw [storedSecrets_tr3Clean_eq]
  obtain ⟨baF, _, hbaF, hserF⟩ := bool_serialize_singleton_head false
  obtain ⟨baT, _, hbaT, hserT⟩ := bool_serialize_singleton_head true
  subst hbaF; subst hbaT
  have hb0 : SafeAndBytes interp S g pts cleanMasterCs bs_b0 (DY.Literal.literalToBytes ⟨#[0]⟩) :=
    sab_lit_short (by decide) rfl
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 (DY.Literal.literalToBytes ⟨#[1]⟩) :=
    sab_lit_short (by decide) rfl
  have halice : SafeAndBytes interp S g pts cleanMasterCs aliceUtf8Bytes
      (DY.Literal.literalToBytes "alice".toUTF8) :=
    sab_lit_short (by rw [alice_utf8_size]; decide) rfl
  have hbob : SafeAndBytes interp S g pts cleanMasterCs bobUtf8Bytes
      (DY.Literal.literalToBytes "bob".toUTF8) :=
    sab_lit_short (by rw [bob_utf8_size]; decide) rfl
  have h1 : DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikASkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "alice".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        ikASkClean := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
    rfl
  have h2 : DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikBSkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        ikBSkClean := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
    rfl
  have h3 : DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkBSkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[1]⟩]
        spkBSkClean := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
    rfl
  have h4 : DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskBClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        pqskBClean := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
    rfl
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [h1]
    exact (sab_concatPrefixes (psBs := secIkAPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons halice (.cons hb0 (.cons hb0 .nil))))))))) hb.ikASk
      (fun _ => mem_csSecrets_0)).2
  · rw [h2]
    exact (sab_concatPrefixes (psBs := secIkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb0 (.cons hb0 .nil))))))) hb.ikBSk
      (fun _ => mem_csSecrets_1)).2
  · rw [h3]
    exact (sab_concatPrefixes (psBs := secSpkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb0 (.cons hb1 .nil))))))) hb.spkBSk
      (fun _ => mem_csSecrets_2)).2
  · rw [h4]
    exact (sab_concatPrefixes (psBs := secPqskBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb1 (.cons hb0 .nil))))))) hb.pqskB
      (fun _ => mem_csSecrets_3)).2
public theorem safeMemoReal_allStates {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hb : CleanTmplBundle interp S g pts) :
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA1Clean 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA2Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"bob", stB3Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"bob", stB4Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  have hmyIk := hb.serIkA.2
  have hpeerIk := hb.serIkB.2
  have hspkPk : SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs oClean.spk :=
    hb.spkBPk.2
  have hck0 := hb.keysCk.2
  have hrkA0 := hb.stA0Rk.2
  have hdhsA := hb.dhsASk.2
  have hdhsAPk := hb.dhsAPk.2
  have hcks0 := hb.stA0Cks.2
  have hsid0 := hb.stA0Sid.2
  have hcks1 := hb.stA1Cks.2
  have hcks2 := hb.stA2Cks.2
  have hspqrA0 := hb.spqrA0.2
  have hspqrA1 := hb.spqrA1.2
  have hspqrA2 := hb.spqrA2.2
  have hrkB3 := hb.rkB3.2
  have hdhsB := hb.dhsBSk.2
  have hcksB3 := hb.cksB3.2
  have hspqrB3 := hb.spqrB3.2
  have hspqrB4 := hb.spqrB4.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA0Clean⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqrA0 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0
      · exact hdhsA
      · exact hcks0
      · exact hsid0
    · intro c hcm; simp only [stA0Clean, localAliceStartState, List.mem_singleton] at hcm
      subst hcm; exact ⟨hspkPk, hck0⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA1Clean 64⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqrA1 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0
      · exact hdhsA
      · exact hcks1
      · exact hsid0
    · intro c hcm; simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hcm
      subst hcm; exact ⟨hspkPk, hck0⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA2Clean 64 64⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqrA2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0
      · exact hdhsA
      · exact hcks2
      · exact hsid0
    · intro c hcm; simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hcm
      subst hcm; exact ⟨hspkPk, hck0⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"bob", stB3Clean 64 64⟩)
      (cLast := recvChainB3Clean 64 64)
      rfl rfl (Or.inr rfl) (Or.inl rfl) hspqrB3 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpeerIk
      · exact hmyIk
      · exact hrkB3
      · exact hdhsB
      · exact hcksB3
      · exact hsid0
    · intro c hcm; simp only [stB3Clean, recvChainB3Clean, List.mem_singleton] at hcm
      subst hcm; exact ⟨hdhsAPk, hcks2⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"bob", stB3Clean 64 64⟩)
      (cLast := recvChainB3Clean 64 64)
      rfl rfl (Or.inr rfl) (Or.inl rfl) hspqrB4 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpeerIk
      · exact hmyIk
      · exact hrkB3
      · exact hdhsB
      · exact hcksB3
      · exact hsid0
    · intro c hcm; simp only [stB3Clean, recvChainB3Clean, List.mem_singleton] at hcm
      subst hcm; exact ⟨hdhsAPk, hcks2⟩

/-! ## 4. Clean Prefix Explanations & Representations (`ev012`, `ev0123`, `ev01234`) -/

public theorem explains_clean_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss3Clean 64 64) (vis3Clean 64 64)
      [.run ev0, .run ev1, .run ev2] ∧
    (⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ : PreKeyRep) ∈
      preKeyRepresentationsOn interp r S (gClean g) (runTrace r (ss3Clean 64 64)) ev3.input := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hex.1 (by simp) (by simp)
  obtain ⟨hspkSig_g, hpqpk_g, hpqpkSig_g⟩ := spkSig_pqpk_gamma_of_fits_real hp hex.1
  have hspk_g := hb.spkBPk.1
  have hek_g := hb.ek.1
  have hct_g := hb.ct.1
  have hm1_g := hb.m1.1
  have hm2_g := hb.m2.1
  have hikA_sec : r.ikASecBytes = setup.aliceId := ikASecBytes_eq_of_fits hp
  have hpub_alice : DY.Libsignal.Composed.Refinement.pubBytes interp setup.aliceId =
      x25519PubBytesFast setup.aliceId :=
    interp_x25519Pub_real hReal (by decide +kernel)
  refine ⟨?_, ?_⟩
  · refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
            ghostWF_gClean_vis3Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            ⟨hex.2.2.1.1, hex.2.2.1.2.1,
              stepsWF_ss3Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
              stepsStateFaithful_ss3Clean r 64 64⟩,
            ?_⟩
    unfold MatchesEvents
    rw [setupTrace_eq_of_fits hp]
    set v0 := stepView s0Clean (setupTrace r0) (runWrapped ev0)
    set v1 := stepView (s1Clean 64) tr1Clean (runWrapped ev1)
    set v2 := stepView (s2Clean 64) (tr2Clean 64) (runWrapped ev2)
    have hvis_eq : vis3Clean 64 64 = v0 ++ (v1 ++ (v2 ++ [])) := by
      simp [vis3Clean, v0, v1, v2, List.append_assoc]
    have hss_eq : ss3Clean 64 64 =
        ([] : List Step) ++ s0Clean ::
          (([] : List Step) ++ s1Clean 64 :: (([] : List Step) ++ s2Clean 64 :: [])) := rfl
    rw [hvis_eq, hss_eq]
    have hRun0 : RunMatches interp r S (gClean g) (setupTrace r0) s0Clean ev0 v0 none := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).1, (matchesSetupPeer_s012Clean hp 64 64).1,
              s0Clean_runs.1, ⟨Symbolic.BugInjection.hexBytes "", rfl⟩, rfl, ?_⟩
      refine ⟨{ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
                layout := .bundle, anchor := none },
              rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++
                [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
              [], ?_, ?_, drawsMatch_s0Clean_real interp r S g, rfl,
              trivial, fun _ _ => trivial⟩
      · rw [List.append_nil]; exact stepView_s0Clean_eq
      · refine ⟨rfl, ?_⟩
        dsimp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch]
        rw [ev0_input_eq_fast, hspk_g, hspkSig_g, hpqpk_g, hpqpkSig_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun0 ?_
    dsimp only [runSteps, nextBundleIds]
    rw [s0Clean_runs.2]
    have hRun1 : RunMatches interp r S (gClean g) tr1Clean (s1Clean 64) ev1 v1
        (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).2.1, (matchesSetupPeer_s012Clean hp 64 64).2.1,
              (s1Clean_runs 64).1, ⟨c1Fast, ev1_exit_eq_fast⟩, rfl, ?_⟩
      refine ⟨⟨.pt, [randTerm 31 32], .single, none⟩,
              ([(randTerm 32 64, 64)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1),
              [⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩],
              stepView_s1Clean_eq 64, ?_, drawsMatch_s1Clean_64_real interp r S g, ?_,
              trivial, fun _ _ => trivial⟩
      · refine ⟨rfl, ?_⟩
        dsimp only [List.map]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
        rfl
      · unfold OutputsMatch
        have hcmd1 : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
        rw [ev1_exit_eq_fast, hcmd1]
        refine ⟨⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩, rfl, rfl, ?_⟩
        dsimp only [SendMatches]
        refine ⟨(bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1,
          (bundlePreKeyIds ev0InFast).2.2, by rw [bundlePreKeyIds_ev0], ?_⟩
        rw [hp.hregA, hikA_sec, hpub_alice, hek_g, hct_g, hm1_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun1 ?_
    dsimp only [runSteps, nextBundleIds]
    rw [(s1Clean_runs 64).2]
    have hRun2 : RunMatches interp r S (gClean g) (tr2Clean 64) (s2Clean 64) ev2 v2
        (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).2.2, (matchesSetupPeer_s012Clean hp 64 64).2.2,
              (s2Clean_runs 64 64).1, ⟨c2Fast, ev2_exit_eq_fast⟩, rfl, ?_⟩
      refine ⟨⟨.pt, [randTerm 38 32], .single, none⟩,
              ([(randTerm 39 64, 64)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1),
              [⟨.send, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeySend, none⟩],
              stepView_s2Clean_eq 64 64, ?_, drawsMatch_s2Clean_64_real interp r S g, ?_,
              trivial, fun _ _ => trivial⟩
      · refine ⟨rfl, ?_⟩
        dsimp only [List.map]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
        rfl
      · unfold OutputsMatch
        have hcmd2 : ev2.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
        rw [ev2_exit_eq_fast, hcmd2]
        refine ⟨⟨.send, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeySend, none⟩, rfl, rfl, ?_⟩
        dsimp only [SendMatches]
        refine ⟨(bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1,
          (bundlePreKeyIds ev0InFast).2.2, by rw [bundlePreKeyIds_ev0], ?_⟩
        rw [hp.hregA, hikA_sec, hpub_alice, hek_g, hct_g, hm2_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun2 ?_
    exact MatchesEventsAt.nil (fun _ h => nomatch h)
  · rw [runTrace_ss3Clean hp]
    obtain ⟨hak_ek, hak_ct, hak_m2⟩ := attackerKnows_c2_tr3Clean 64 64
    refine ⟨hak_ek, hak_ct, hak_m2, ?_, p_c2, parsePreKeyWire_ev3, msg2Clean 64 64,
            parse_m2Clean 64 64, ?_⟩
    · refine ⟨p_c2, parsePreKeyWire_ev3, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_,
              false, opkNamed_ev3_false⟩
      · dsimp only; rw [hek_g]; decide +kernel
      · dsimp only; rw [hct_g]; decide +kernel
      · dsimp only; rw [hm2_g]; decide +kernel
      · rw [hp.hspkId]; decide +kernel
      · rw [hp.hkpkId]; decide +kernel
      · rw [hikA_sec, hpub_alice]; decide +kernel
    · have hw2_g := hb.wire2.1
      have hmac2_g := hb.mac2.1
      have hct2_g := hb.ct2.1
      have hrk2_g := hb.dhsAPk.1
      have hpq2_g := hb.pqm2.1
      refine ⟨?_, ?_, spqrHeaded_computeMac_false _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw2_g]; decide +kernel
      · rw [hmac2_g]; decide +kernel
      · rw [hct2_g]; decide +kernel
      · change gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _
        rw [hrk2_g]; decide +kernel
      · change gamma interp S (gClean g) (pqm2Clean 64 64) = _
        rw [hpq2_g]; decide +kernel
      · change (1 : UInt32).toNat = p_c2.inner.counter.toNat; decide +kernel
      · change messageVersion.toNat = p_c2.inner.messageVersion.toNat; decide +kernel

private theorem tryFrom_message_of_parsePreKeyWire_real {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p.message = .ok p.inner := by
  unfold parsePreKeyWire at hp
  split at hp
  · split at hp
    · unfold parsePreKey at hp
      split at hp
      · cases hp
      · dsimp only at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · split at hp
            · split at hp
              · split at hp
                · next inner htry' =>
                  injection hp with hp'; subst hp'; exact htry'
                · cases hp
              · cases hp
            · cases hp
    · cases hp
  · cases hp

public theorem m1Clean_mem_recvReps_of_ak_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hak : (m1Clean 64).AttackerKnows tr) :
    m1Clean 64 ∈ recvRepresentationsOn interp S (gClean g) tr p_c1.message := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hm1_g := hb.m1.1
  have hw_g := hb.wire1.1
  have hm_g := hb.mac1.1
  have hc_g := hb.ct1.1
  have hr_g := hb.dhsAPk.1
  have hp_g := hb.pqm1.1
  refine ⟨hak, ?_, by rw [parse_m1Clean]; rfl, ?_⟩
  · rw [hm1_g]; decide +kernel
  · intro msg hparse
    rw [parse_m1Clean] at hparse
    injection hparse with hmsg; subst hmsg
    refine ⟨?_, ?_, spqrHeaded_computeMac_false _ _ _ _, ?_⟩
    · rw [hw_g]; decide +kernel
    · rw [hm_g]; decide +kernel
    · have htry := tryFrom_message_of_parsePreKeyWire_real parsePreKeyWire_ev4
      intro m hm
      rw [htry] at hm
      injection hm with hm_eq; subst hm_eq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hc_g]; decide +kernel
      · change gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _
        rw [hr_g]; decide +kernel
      · change gamma interp S (gClean g) (pqm1Clean 64) = _
        rw [hp_g]; decide +kernel
      · change (0 : UInt32).toNat = p_c1.inner.counter.toNat; decide +kernel
      · change messageVersion.toNat = p_c1.inner.messageVersion.toNat; decide +kernel

public theorem explains_clean_ev0123_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss4Clean 64 64) (vis4Clean 64 64)
      [.run ev0, .run ev1, .run ev2, .run ev3] := by
  obtain ⟨hex3, hrep3⟩ := explains_clean_ev012_real hc hReal hSpqr hp hex
  refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
          ghostWF_gClean_vis4Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
          ⟨hex.2.2.1.1, hex.2.2.1.2.1,
            stepsWF_ss4Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            stepsStateFaithful_ss4Clean r 64 64⟩,
          ?_⟩
  have hss_eq : ss4Clean 64 64 = ss3Clean 64 64 ++ [s3Clean] := rfl
  have hvis_eq : vis4Clean 64 64 =
      vis3Clean 64 64 ++ stepView s3Clean (tr3Clean 64 64) (runWrapped ev3) := rfl
  have hevs_eq : ([.run ev0, .run ev1, .run ev2, .run ev3] : List CliEvent) =
      [.run ev0, .run ev1, .run ev2] ++ [.run ev3] := rfl
  unfold MatchesEvents
  rw [hss_eq, hvis_eq, hevs_eq]
  refine matchesEventsAt_snoc_run1 hex3.2.2.2 fun ids => ?_
  have hrs3 : runSteps (ss3Clean 64 64) (setupTrace r) = tr3Clean 64 64 :=
    runTrace_ss3Clean hp 64 64
  rw [hrs3]
  rw [runTrace_ss3Clean hp] at hrep3
  refine ⟨rfl, rfl, trivial, hp.ha.symm, (s3Clean_runs 64 64).1, ⟨ev2.input, rfl⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeyRecv, none⟩,
          [rngEntry dhsBClean],
          [⟨.accept, [randTerm 38 32], .single, some 47⟩],
          stepView_s3Clean_eq 64 64,
          ⟨rfl, hrep3.2.2.2.1, opkNamed_ev3_false⟩,
          ?_, ?_, hrep3, ?_⟩
  · refine ⟨[ev3.coins.take 32], ?_, ⟨ev3.coins.drop 32, by simp [List.take_append_drop]⟩,
      List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
    · intro p hp_mem; rcases List.mem_singleton.mp hp_mem with rfl; decide +kernel
    · simp only [rngEntry, dhsBClean, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
      rw [show (gClean g).σ 45 32 = dagBytes 127 from rfl]
      decide +kernel
  · unfold OutputsMatch
    have hcmd3 : ev3.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
    have hexit3 : ev3.exit = some (0, ev2.input) := ev3_exit_eq_ev2_input
    rw [hexit3, hcmd3]
    refine ⟨⟨.accept, [randTerm 38 32], .single, some 47⟩, rfl, rfl, ?_⟩
    dsimp only [List.map]
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
    rfl
  · unfold PathFaithfulAt s3Clean
    dsimp only
    rintro p _ ⟨ek, hek_mem, _⟩
    rw [bobDoneBaseKeys_tr3Clean_nil] at hek_mem
    cases hek_mem

public theorem explains_clean_ev01234_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss5Clean 64 64) (vis5Clean 64 64)
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := by
  have hex4 := explains_clean_ev0123_real hc hReal hSpqr hp hex
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hex.1 (by simp) (by simp)
  have hek_g := hb.ek.1
  have hm1_g := hb.m1.1
  have hsec0 : secretBytes r 0 = setup.aliceId := hp.hsec0
  refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
          ghostWF_gClean_vis5Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
          ⟨hex.2.2.1.1, hex.2.2.1.2.1,
            stepsWF_ss5Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            stepsStateFaithful_ss5Clean r 64 64⟩,
          ?_⟩
  have hss_eq : ss5Clean 64 64 = ss4Clean 64 64 ++ [s4Clean] := rfl
  have hvis_eq : vis5Clean 64 64 =
      vis4Clean 64 64 ++ stepView s4Clean (tr4Clean 64 64) (runWrapped ev4) := rfl
  have hevs_eq : ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] : List CliEvent) =
      [.run ev0, .run ev1, .run ev2, .run ev3] ++ [.run ev4] := rfl
  unfold MatchesEvents
  rw [hss_eq, hvis_eq, hevs_eq]
  refine matchesEventsAt_snoc_run1 hex4.2.2.2 fun ids => ?_
  have hrs4 : runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 :=
    runTrace_ss4Clean hp 64 64
  rw [hrs4]
  refine ⟨rfl, rfl, trivial, trivial, (s4Clean_runs 64 64).1,
    ⟨ev1.input, ev4_exit_eq_ev1_input⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [m1Clean 64], .preKeyInner (sessionBaseKeys (tr4Clean 64 64) 54), none⟩,
          [],
          [⟨.accept, [randTerm 31 32], .single, none⟩],
          stepView_s4Clean_eq 64 64,
          ?_,
          ⟨[], fun _ h => False.elim (List.not_mem_nil h), ⟨ev4.coins, rfl⟩, .nil⟩,
          ?_, ?_, ?_⟩
  · refine ⟨rfl, m1Clean 64, p_c1, rfl, parsePreKeyWire_ev4, by decide +kernel, ?_,
      ⟨oClean.ek, oClean_ek_mem_sessionBaseKeys_tr4Clean 64 64, ?_⟩, ?_⟩
    · have hpub_alice : DY.Libsignal.Composed.Refinement.pubBytes interp setup.aliceId =
          x25519PubBytesFast setup.aliceId :=
        interp_x25519Pub_real hReal (by decide +kernel)
      rw [hsec0, hpub_alice]; decide +kernel
    · rw [hek_g]; decide +kernel
    · rw [hm1_g]; decide +kernel
  · unfold OutputsMatch
    have hcmd4 : ev4.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
    have hexit4 : ev4.exit = some (0, ev1.input) := ev4_exit_eq_ev1_input
    rw [hexit4, hcmd4]
    refine ⟨⟨.accept, [randTerm 31 32], .single, none⟩, rfl, rfl, ?_⟩
    dsimp only [List.map]
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
    rfl
  · intro p hp_eq
    have hp_c1 : p = p_c1 := Option.some.inj (hp_eq.symm.trans parsePreKeyWire_ev4)
    subst hp_c1
    exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex.1 (attackerKnows_c1_tr4Clean 64 64)
  · intro p hp_eq
    have hp_c1 : p = p_c1 := Option.some.inj (hp_eq.symm.trans parsePreKeyWire_ev4)
    subst hp_c1
    refine ⟨oClean.ek, oClean_ek_mem_bobDoneBaseKeys_tr4Clean 64 64, ?_⟩
    rw [hek_g]; decide +kernel

/-! ## 5. Kyber Mismatch, Reselect, `bobTrials`, `whisperTrials`, & `ReadCollisionCli` Refutations -/

private theorem not_kyberMismatchOn_oClean_ct_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : PreKeyFields} {x : PreKeyRep}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r)
    (hxct : x.ct = oClean.ct) :
    ¬ KyberMismatchOn interp r S (gClean g) p x := by
  have hpub_term : r.pqpkPubTerm = pqpkBClean := by
    unfold ProtocolSetup.pqpkPubTerm
    rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
  have hct_eq : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 := by
    rw [hxct, hpub_term]
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
    dsimp only; rw [setupTrace_r0_len]; rfl
  have hpk : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hp.hpqpkPub
  have hsk : r.kyberSecB = setup.kyberSec := hp.hkyberSec
  have he : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  exact not_kyberMismatchOn_of_kemEncap_bounded
    (maxExtra := defaultKyberFuel) (ct := dagBytes 70) (ss := dagBytes 71)
    hReal hct_eq
    (by rw [hpk]; decide +kernel)
    (by rw [hsk]; decide +kernel)
    (by rw [he]; decide +kernel)
    (by rw [hpk, he]; exact kyber_clean_enc)
    (by rw [hsk]; exact kyber_clean_dec)

private theorem hat26_tr3Clean :
    ((tr3Clean 64 64).at? 26 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ct) := by
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr me stIdx cl st pqSalt i e h
    unfold localEncTr
    exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc h))))))
  have hat26_1 : (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) =
      some (CompTrace.NetE oClean.ct) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc ?_)))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  exact liftEnc (liftEnc hat26_1)

private theorem not_stepReadsBobStart_s3Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {input : HwBytes}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r) :
    ¬ Symbolic.BugInjection.Proofs.RealPrims.NoCollision.StepReadsBobStartMismatch
        interp r S (gClean g) (runTrace r (ss3Clean 64 64)) input ⟨25, 26, 44⟩ := by
  have hpub_term : r.pqpkPubTerm = pqpkBClean := by
    unfold ProtocolSetup.pqpkPubTerm
    rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
  have hpk : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hp.hpqpkPub
  have hsk : r.kyberSecB = setup.kyberSec := hp.hkyberSec
  have he : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  refine not_stepReadsCollisionOn_bobStart_real
    (e₀ := randTerm 23 32) (maxExtra := defaultKyberFuel)
    (ctBytes := dagBytes 70) (ssBytes := dagBytes 71) hReal ?_
    (by rw [hpk]; decide +kernel)
    (by rw [hsk]; decide +kernel)
    (by rw [he]; decide +kernel)
    (by rw [hpk, he]; exact kyber_clean_enc)
    (by rw [hsk]; exact kyber_clean_dec)
  intro ct hsent _
  rw [runTrace_ss3Clean hp, DY.Trace.getMessageSentAt_eq_1, hat26_tr3Clean]
    at hsent
  injection hsent with hct
  rw [← hct, hpub_term]
  unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
  dsimp only; rw [setupTrace_r0_len]; rfl

public theorem not_readCollisionCli_ss4Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {evs : List CliEvent}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r) :
    ¬ ReadCollisionCli interp r S (gClean g) (ss4Clean 64 64) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hm_col⟩
  unfold ss4Clean at hss
  cases ss₁ with
  | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
  | cons a0 ss₁ =>
    simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
    cases ss₁ with
    | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
    | cons a1 ss₁ =>
      simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
      cases ss₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
      | cons a2 ss₁ =>
        simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
        cases ss₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, _⟩
          exact not_stepReadsBobStart_s3Clean_real hReal hp hm_col
        | cons _ _ =>
          simp at hss

public theorem not_reselectCollisionOn_c1_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry} {salts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ¬ ReselectCollisionOn interp r S (gClean g) tr vis salts (m1Clean 64) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = dagBytes 73 :=
    hb.dhsAPk.1
  rintro ⟨msg, hparse, rk, hrk_mem, hγ_eq, hrk_ne, _⟩
  rw [parse_m1Clean] at hparse
  injection hparse with hmsg; subst hmsg
  rw [storedRatchetKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hrk_mem
  unfold storedRatchetKeys at hrk_mem
  rw [List.mem_append] at hrk_mem
  have hmsg_rk : (msg1Clean 64).ratchetKey = DY.DiffieHellman.dhPk stA0Clean.dhs := rfl
  rcases hrk_mem with hrk_av | hrk_sk
  · rw [List.mem_flatMap] at hrk_av
    obtain ⟨st, hst_mem, hrk_recv⟩ := hrk_av
    rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · simp only [stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_ne (hrk_recv.trans hmsg_rk.symm)
    · simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_ne (hrk_recv.trans hmsg_rk.symm)
  · rw [List.mem_filterMap] at hrk_sk
    obtain ⟨i, hi_mem, hi_eq⟩ := hrk_sk
    have hi_lt : i < tr.length := List.mem_range.mp hi_mem
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi_eq
        split at hi_eq
        · injection hi_eq with hrk_pk
          have ⟨hpk, _, _⟩ := hsk i hi_lt s pk n seed rIdx srcIdx hev
          exact hrk_ne (hrk_pk.symm.trans (hpk.trans hmsg_rk.symm))
        · cases hi_eq
      | _ => cases hi_eq

private theorem gamma_trMsgKeys_congr_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp)
    {salt₁ salt₂ : DY.Bytes} (seed : DY.Bytes)
    (hsalt : gamma interp S g salt₁ = gamma interp S g salt₂) :
    let mk₁ := trMsgKeys salt₁ seed
    let mk₂ := trMsgKeys salt₂ seed
    (gamma interp S g mk₁.cipherKey, gamma interp S g mk₁.macKey, gamma interp S g mk₁.iv) =
      (gamma interp S g mk₂.cipherKey, gamma interp S g mk₂.macKey, gamma interp S g mk₂.iv) := by
  dsimp only [trMsgKeys]
  have hprk : gamma interp S g (hmac salt₁ seed) = gamma interp S g (hmac salt₂ seed) := by
    rw [gamma_hmac_real S g hReal, gamma_hmac_real S g hReal, hsalt]
  rw [gamma_hkdfBlock1_real S g hReal, gamma_hkdfBlock1_real S g hReal,
      gamma_hkdfBlock2_real S g hReal, gamma_hkdfBlock2_real S g hReal,
      gamma_hkdfBlock3_real S g hReal, gamma_hkdfBlock3_real S g hReal, hprk]

private theorem computeMac_trMsgKeys_seed_inj {salt₁ seed₁ a₁ b₁ w₁ salt₂ seed₂ a₂ b₂ w₂ : DY.Bytes}
    (h : computeMac (trMsgKeys salt₁ seed₁).macKey a₁ b₁ w₁ =
      computeMac (trMsgKeys salt₂ seed₂).macKey a₂ b₂ w₂) :
    seed₁ = seed₂ := by
  have h1 := congrArg (fun x : DY.Bytes => x.view? DY.Trunc.Trunc8.SubF) h
  dsimp only [computeMac, DY.Trunc.trunc8] at h1
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h1
  injection h1 with hsub1
  have h1' : hmac (trMsgKeys salt₁ seed₁).macKey (DY.Concat.concat a₁ (DY.Concat.concat b₁ w₁)) =
      hmac (trMsgKeys salt₂ seed₂).macKey (DY.Concat.concat a₂ (DY.Concat.concat b₂ w₂)) :=
    congrArg (·.input) hsub1
  have h2 := congrArg (fun x : DY.Bytes => x.view? DY.KdfExtract.KdfExtract.SubF) h1'
  dsimp only [hmac, DY.KdfExtract.kdfExtract] at h2
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h2
  injection h2 with hsub2
  have h2' : (trMsgKeys salt₁ seed₁).macKey = (trMsgKeys salt₂ seed₂).macKey :=
    congrArg (·.salt) hsub2
  have h3 := congrArg (fun x : DY.Bytes => x.view? DY.KdfExtract.KdfExtract.SubF) h2'
  dsimp only [trMsgKeys, hkdfBlock2, hmac, DY.KdfExtract.kdfExtract] at h3
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h3
  injection h3 with hsub3
  have h3' : DY.KdfExtract.kdfExtract salt₁ seed₁ = DY.KdfExtract.kdfExtract salt₂ seed₂ :=
    congrArg (·.salt) hsub3
  have h4 := congrArg (fun x : DY.Bytes => x.view? DY.KdfExtract.KdfExtract.SubF) h3'
  dsimp only [DY.KdfExtract.kdfExtract] at h4
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h4
  injection h4 with hsub4
  exact congrArg (·.ikm) hsub4

private theorem bobTrials_c2_eq {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
      [{ peerIk := stA0Clean.myIk,
         myIk := stA0Clean.peerIk,
         extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                   stA0Clean.cks, (stA2Clean 64 64).cks,
                   (kdfCk stA0Clean.cks).2],
         ownSalts := [spqrKeyC2TrialClean],
         seed? := some (kdfCk (stA1Clean 64).cks).2 }] := by
  rw [bobTrials_eq_of_parties hp.ha hp.hb hp.hopk tr _ _ _ (by decide)]
  have hp_pre : p_c2.preKeyId = none := by decide
  have hikA : r0.ikAPubTerm = ikAPkClean := by
    unfold ProtocolSetup.ikAPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBPub : r0.ikBPubTerm = ikBPkClean := by
    unfold ProtocolSetup.ikBPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBSec : r0.ikBSecTerm = ikBSkClean := by
    unfold ProtocolSetup.ikBSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hspkSec : r0.spkSecTerm = spkBSkClean := by
    unfold ProtocolSetup.spkSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hpqskSec : r0.pqskSecTerm = pqskBClean := by
    unfold ProtocolSetup.pqskSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hkeys :
      (let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskBClean oClean.ct)).getD
        (DY.PQKem.kemRejKey pqskBClean oClean.ct)
       DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
         (DY.Libsignal.PQXDH.agree ikAPkClean spkBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek ikBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek spkBSkClean)
         none ss)) = oClean.keys := by
    have hba := Symbolic.Proofs.Tests.Shared.Composed.Runs.bobAgreement_honest ikASkClean
      (randTerm 22 32) ikBSkClean spkBSkClean pqskBClean (randTerm 23 32)
    have hlen := setupTrace_r0_len
    unfold oClean CompTrace.aliceOut; dsimp only; rw [hlen]
    unfold DY.Libsignal.PQXDH.bobAgreement at hba
    exact Option.some.inj hba
  have hcc :
      (createChain oClean.keys.rk (msg2Clean 64 64).ratchetKey spkBSkClean).2 = stA0Clean.cks := by
    change (createChain oClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) spkBSkClean).2 =
      stA0Clean.cks
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
    rfl
  have hguard :
      (!(decide (DY.X25519.leValue (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) <
            DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) &&
          !DY.Libsignal.PQXDH.x25519LowOrder oClean.ek &&
          decide ((msg2Clean 64 64).version = messageVersion) &&
          !DY.X25519.isLowOrderKey (p_c2.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) &&
          !DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey &&
          (none : Option DY.Bytes).all fun s => !DY.Libsignal.PQXDH.opkUsedB tr r0.bob (DY.DiffieHellman.dhPk s))) =
        false := by
    have hlow_ek : DY.Libsignal.PQXDH.x25519LowOrder oClean.ek = false := by
      unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
      dsimp only; rw [setupTrace_r0_len]
      exact x25519LowOrder_dhPk_false (randTerm 22 32)
    have hlow_rk : DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey = false :=
      x25519LowOrder_dhPk_false stA0Clean.dhs
    have hver : (msg2Clean 64 64).version = messageVersion := rfl
    rw [hlow_ek, hlow_rk, hver]
    dsimp only [Option.all]
    decide +kernel
  have hp_idx : preKeySpqrIndex p_c2 = 2 := by decide +kernel
  obtain ⟨st_own, hown⟩ : ∃ st_own,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (msg2Clean 64 64).pqRatchet 2 = some (st_own, spqrKeyC2TrialClean) := by
    change ∃ st_own,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (pqm2Clean 64 64) 2 = some (st_own, spqrKeyC2TrialClean)
    unfold DY.Spqr.spqrRecv pqm2Clean spqrB2A spqrKeyC2TrialClean DY.Spqr.spqrInit
    rw [spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? (DY.Spqr.encodeSpqrDirectionParams .b2a) = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
        DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes,
        DY.Literal.CanMkLiteral.literalToBytes, _root_.DY.BytesView.view_pack,
        DY.Spqr.Direction.toByte]
    rw [hdir]
    exact ⟨_, rfl⟩
  have hcons :
      DY.Libsignal.TripleRatchet.consumeMessageKey
        { ratchetKey := (msg2Clean 64 64).ratchetKey, chainKey := stA0Clean.cks, index := 0, rIdx := 2 }
        (msg2Clean 64 64).counter =
      some ((kdfCk (stA1Clean 64).cks).2, recvChainB3Clean 64 64) := rfl
  unfold bobTrials
  rw [hp_pre, hikA, hikBPub, hikBSec, hspkSec, hpqskSec]
  dsimp only [Option.map]
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hkeys, hcc, hp_idx, hcons, hown]
  rfl

public theorem not_bobSessionStartCollides_c2_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean g)
        (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
        (honestSaltsOf r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ := by
  unfold BobSessionStartCollidesOrImplicitRejectsOn
  dsimp only
  rw [parse_m2Clean]
  rintro (hkyb | hmemo | hmac)
  · exact not_kyberMismatchOn_oClean_ct_real hReal hp rfl hkyb
  · set pts := plaintextTerms (vis3Clean 64 64) ++ ([] : List DY.Bytes)
    have hpts_eq : pts = cleanPts := by simp [pts, plaintextTerms_vis3Clean]
    have hb := cleanTmplBundle_of_fits (pts := pts) hc hReal hSpqr hp hsetup
      (by rw [hpts_eq]; simp) (by rw [hpts_eq]; simp)
    obtain ⟨hsa0, hsa1, hsa2, _, _⟩ := safeMemoReal_allStates hb
    have hsec := safeMemoReal_storedSecrets_tr3Clean hb
    obtain ⟨hp_spk, hp_ek, hp_dhs, hp_serA, hp_serB, _⟩ := allCleanBytePins_props
    have hserA_raw := sab_congr_bs hb.serIkA hp_serA.symm
    have hserB_raw := sab_congr_bs hb.serIkB hp_serB.symm
    refine not_memoCollisionOn_of_safeMemoReal (shapeFn := cleanShapeFn interp S g)
      masterCandOk_cleanMasterCs ?_ ?_ hmemo
    · intro t ht
      rw [runTrace_ss3Clean hp] at ht
      unfold prefixTerms principalTerms at ht
      rcases List.mem_append.mp ht with hprin | hpt_mem
      · rcases List.mem_append.mp hprin with h12 | hs_mem
        · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
          · rw [sendTerms_vis3Clean] at hsend_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
            rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hb.ek.2
            · exact hb.ct.2
            · exact hb.m1.2
            · exact hb.ek.2
            · exact hb.ct.2
            · exact hb.m2.2
          · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr3Clean_eq] at hst_mem
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
            rcases hst_mem with rfl | rfl | rfl
            · exact hsa0
            · exact hsa1
            · exact hsa2
        · exact hsec t hs_mem
      · rw [plaintextTerms_vis3Clean] at hpt_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
        rcases hpt_mem with rfl | rfl
        · exact hb.pt1.2
        · exact hb.pt2.2
    · intro t ht
      rw [runTrace_ss3Clean hp, honestSaltsOf_ss3Clean hp, bobTrials_c2_eq hp] at ht
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | ht_trial
      · exact hb.ek.2
      · exact hb.ct.2
      · exact hb.m2.2
      · refine safeMemoReal_trialTerms ?_ hb.ct2.2 ?_ t ht_trial
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hb.keysRk.2
          · exact hb.keysCk.2
          · exact hb.keysPqr.2
          · exact hb.stA0Cks.2
          · exact hb.stA2Cks.2
          · exact hb.seed1.2
        · intro seed hseed salt hsalt
          injection hseed with hseed_eq; subst hseed_eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 60) (macBase := 64)
              hb.zero32 hb.seed2 hserA_raw hserB_raw hb.wire2 rfl rfl rfl rfl rfl rfl
              (fun _ => mem_tg60)
            exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
          · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 66) (macBase := 70)
              hb.salt1 hb.seed2 hserA_raw hserB_raw hb.wire2 rfl rfl rfl rfl rfl rfl
              (fun _ => mem_tg66)
            exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
          · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 45) (macBase := 50)
              hb.salt2 hb.seed2 hserA_raw hserB_raw hb.wire2 rfl rfl rfl rfl rfl rfl
              (fun _ => mem_tg45)
            exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
  · rw [runTrace_ss3Clean hp, honestSaltsOf_ss3Clean hp, bobTrials_c2_eq hp] at hmac
    have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
    have hγ_keyB3 := hb.spqrKeyB3.1
    have hγ_salt2 := hb.salt2.1
    rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, _, _, hne⟩ |
        ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, _⟩
    · rcases List.mem_singleton.mp hctx with rfl
      injection hseed with rfl
      rcases List.mem_singleton.mp hk with rfl
      exact hne (salt2Clean 64 64) (by simp)
        (gamma_trMsgKeys_congr_real S (gClean g) hReal _ (hγ_salt2.trans hγ_keyB3.symm))
    · rcases List.mem_singleton.mp hctx with rfl
      rcases List.mem_singleton.mp hctx₀ with rfl
      cases hseed
      cases hseed₀
      exact hne_seed rfl

public theorem not_recvCollisionOn_c1_of_clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ¬ RecvCollisionOn interp r S (gClean g) tr vis
        [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (m1Clean 64) := by
  unfold RecvCollisionOn
  dsimp only
  rw [parse_m1Clean]
  set pts := plaintextTerms vis ++ ([] : List DY.Bytes)
  have hpts_eq : pts = cleanPts := by simp [pts, hpt]
  have hb := cleanTmplBundle_of_fits (pts := pts) hc hReal hSpqr hp hsetup
    (by rw [hpts_eq]; simp) (by rw [hpts_eq]; simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (msg1Clean 64).ratchetKey = dagBytes 73 := hb.dhsAPk.1
  have hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠
        gamma interp S (gClean g) (msg1Clean 64).ratchetKey := by
    rw [hγ_spk, hγ_dhs]; decide +kernel
  have hspk_ne_dhs : oClean.spk ≠ (msg1Clean 64).ratchetKey :=
    fun h => hspk_ne_dhs_γ (congrArg _ h)
  have hlow : DY.X25519.x25519LowOrder (msg1Clean 64).ratchetKey = false :=
    x25519LowOrder_dhPk_false stA0Clean.dhs
  have hfindA0 : DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv
      (msg1Clean 64).ratchetKey = none := by
    simp [stA0Clean, localAliceStartState, DY.Libsignal.TripleRatchet.findRecvChain, hspk_ne_dhs]
  have hfiltA0 : (stA0Clean.toDRState.recv.filter fun c =>
      decide (gamma interp S (gClean g) c.ratchetKey =
        gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := by
    simp [stA0Clean, localAliceStartState, hspk_ne_dhs_γ]
  have hhalfA0 : DY.Libsignal.TripleRatchet.recvHalfStep stA0Clean.toDRState
      (msg1Clean 64).ratchetKey =
      some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
            { ratchetKey := (msg1Clean 64).ratchetKey,
              chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
              index := 0, rIdx := stA0Clean.rIdx + 2 }) := by
    unfold DY.Libsignal.TripleRatchet.recvHalfStep; rw [hlow]; rfl
  -- Classify every `ctx ∈ whisperTrials interp r S (gClean g) tr (msg1Clean 64)`
  have hctx_cases : ∀ ctx ∈ whisperTrials interp r S (gClean g) tr (msg1Clean 64),
      (ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
       (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                     (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
        ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
       ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 ∧
       (∀ k ∈ ctx.ownSalts,
         k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)) ∨
      (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
      (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
       ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2 ∧
       (∀ k ∈ ctx.ownSalts,
         k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)) := by
    intro ctx hctx
    have hver : (msg1Clean 64).version = messageVersion := rfl
    have hcnt0 : (msg1Clean 64).counter = 0 := rfl
    unfold whisperTrials at hctx
    rw [availableStates_eq_of_parties hp.ha hp.hb hp.hopk] at hctx
    simp only [hver, ↓reduceIte, List.mem_flatMap] at hctx
    obtain ⟨st, hst_mem, hctx_st⟩ := hctx
    rw [ownKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hctx_st
    have hownA : ∀ {stA : TRState}, stA.initiator = true →
        ∀ k ∈ ownKeys r0 tr stA (msg1Clean 64),
          k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
          k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
          k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack := by
      intro stA hinit k hk
      unfold ownKeys at hk
      obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hst'_av, hst'_i⟩ := List.mem_filter.mp hst'_f
      rw [hinit, beq_iff_eq] at hst'_i
      rcases havail st' hst'_av with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · cases hst'_i
      · cases hst'_i
    have hownB : ∀ {stB : TRState}, stB.initiator = false →
        ∀ k ∈ ownKeys r0 tr stB (msg1Clean 64),
          k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
          k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack := by
      intro stB hinit k hk
      unfold ownKeys at hk
      obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hst'_av, hst'_i⟩ := List.mem_filter.mp hst'_f
      rw [hinit, beq_iff_eq] at hst'_i
      rcases havail st' hst'_av with rfl | rfl | rfl | rfl | rfl
      · cases hst'_i
      · cases hst'_i
      · cases hst'_i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_append.mp hctx_st with hchain | hsk_mem
    · rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
      · rw [hfiltA0, hfindA0, hhalfA0] at hchain
        simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
          show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
          DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
        subst hchain
        exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
      · have hfilt1 : ((stA1Clean 64).toDRState.recv.filter
            fun c => decide (gamma interp S (gClean g) c.ratchetKey =
              gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
        have hfind1 : DY.Libsignal.TripleRatchet.findRecvChain (stA1Clean 64).recv
            (msg1Clean 64).ratchetKey = none := hfindA0
        have hhalf1 : DY.Libsignal.TripleRatchet.recvHalfStep (stA1Clean 64).toDRState
            (msg1Clean 64).ratchetKey =
            some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                  { ratchetKey := (msg1Clean 64).ratchetKey,
                    chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                    index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
        rw [hfilt1, hfind1, hhalf1] at hchain
        simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
          show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
          DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
        subst hchain
        exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
      · have hfilt2 : ((stA2Clean 64 64).toDRState.recv.filter
            fun c => decide (gamma interp S (gClean g) c.ratchetKey =
              gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
        have hfind2 : DY.Libsignal.TripleRatchet.findRecvChain (stA2Clean 64 64).recv
            (msg1Clean 64).ratchetKey = none := hfindA0
        have hhalf2 : DY.Libsignal.TripleRatchet.recvHalfStep (stA2Clean 64 64).toDRState
            (msg1Clean 64).ratchetKey =
            some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                  { ratchetKey := (msg1Clean 64).ratchetKey,
                    chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                    index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
        rw [hfilt2, hfind2, hhalf2] at hchain
        simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
          show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
          DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
        subst hchain
        exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
      · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB3Clean 64 64).recv
            (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
          simp [stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
        rw [hfindB] at hchain
        simp only [stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
        split at hchain
        · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
            DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
          subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · simp at hchain
      · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB4Clean 64 64).recv
            (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
          simp [stB4Clean, stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
        rw [hfindB] at hchain
        simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
        split at hchain
        · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
            DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
          subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · simp at hchain
    · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hsk_mem
      have hi_lt : i < tr.length := List.mem_range.mp hi_mem
      cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rw [hev] at hi_eq; cases hi_eq
      | some ev =>
        rw [hev] at hi_eq
        cases ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          obtain ⟨rfl, rfl, rfl⟩ := hsk i hi_lt s pk n seed rIdx srcIdx hev
          dsimp only at hi_eq
          split at hi_eq
          · rename_i hcond
            injection hi_eq with hctx_eq; subst hctx_eq
            rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
            · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv
                  (msg1Clean 64).ratchetKey).isSome = true := hcond.1
              rw [hfindA0] at hc1; cases hc1
            · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv
                  (msg1Clean 64).ratchetKey).isSome = true := hcond.1
              rw [hfindA0] at hc1; cases hc1
            · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv
                  (msg1Clean 64).ratchetKey).isSome = true := hcond.1
              rw [hfindA0] at hc1; cases hc1
            · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩)
              split at hk
              · exact hownB rfl k hk
              · cases hk
            · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩)
              split at hk
              · exact hownB rfl k hk
              · cases hk
          · cases hi_eq
        | _ => cases hi_eq
  rintro (hmemo | hmac)
  · obtain ⟨hsa0, hsa1, hsa2, hsb3, hsb4⟩ := safeMemoReal_allStates hb
    have hsec := safeMemoReal_storedSecrets_tr3Clean hb
    obtain ⟨_, _, _, hp_serA, hp_serB, _⟩ := allCleanBytePins_props
    have hserA_raw := sab_congr_bs hb.serIkA hp_serA.symm
    have hserB_raw := sab_congr_bs hb.serIkB hp_serB.symm
    refine not_memoCollisionOn_of_safeMemoReal (shapeFn := cleanShapeFn interp S g)
      masterCandOk_cleanMasterCs ?_ ?_ hmemo
    · intro t ht
      unfold prefixTerms principalTerms at ht
      rcases List.mem_append.mp ht with hprin | hpt_mem
      · rcases List.mem_append.mp hprin with h12 | hs_mem
        · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
          · rw [hsend] at hsend_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
            rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hb.ek.2
            · exact hb.ct.2
            · exact hb.m1.2
            · exact hb.ek.2
            · exact hb.ct.2
            · exact hb.m2.2
          · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hst_mem
            obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_mem
            rcases hst ls hls_mem with rfl | rfl | rfl | rfl | rfl
            · exact hsa0
            · exact hsa1
            · exact hsa2
            · exact hsb3
            · exact hsb4
        · rw [hsec_eq] at hs_mem
          exact hsec t hs_mem
      · rw [hpt] at hpt_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
        rcases hpt_mem with rfl | rfl
        · exact hb.pt1.2
        · exact hb.pt2.2
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htr_mem
      · exact hb.m1.2
      · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
        rcases hctx_cases ctx hctx with
          ⟨hpIk, hmIk, hextra_eq, hseed_eq, _⟩ |
          ⟨hextra_eq, _, hseed_eq⟩ |
          ⟨hpIk, hmIk, hextra_eq, hseed_eq, _⟩
        · refine safeMemoReal_trialTerms ?_ hb.ct1.2 ?_ t ht_ctx
          · intro u hu
            rcases hextra_eq with hex1 | hex2
            · rw [hex1] at hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl
              · exact hb.selfARk.2
              · exact hb.selfACkr.2
              · exact hb.selfACk1.2
            · rw [hex2] at hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hb.selfACkr.2
              · exact hb.selfACk1.2
          · intro seed hs salt hsalt
            rw [hseed_eq] at hs
            have hs_eq := (Option.some.inj hs).symm; subst hs_eq
            have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by
              unfold stA0Clean localAliceStartState; dsimp only; rw [setupTrace_r0_len]
            have hself_tag :
                (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 =
                  cleanTagTerm 58 := by
              change (kdfCk (createChain stA0Clean.rk
                (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs).2).2 = cleanTagTerm 58
              rw [hdhsA_eq]; rfl
            rw [hpIk, hmIk]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
            rcases hsalt with rfl | rfl | rfl
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 72) (macBase := 76)
                hb.zero32 hb.selfASeed hserB_raw hserA_raw hb.wire1
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (fun _ => mem_tg72)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 78) (macBase := 82)
                hb.salt1 hb.selfASeed hserB_raw hserA_raw hb.wire1
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (fun _ => mem_tg78)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 84) (macBase := 88)
                hb.salt2 hb.selfASeed hserB_raw hserA_raw hb.wire1
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
                (fun _ => mem_tg84)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
        · refine safeMemoReal_trialTerms ?_ hb.ct1.2 ?_ t ht_ctx
          · intro u hu; rw [hextra_eq] at hu; rcases List.mem_singleton.mp hu with rfl
            exact hb.stA2Cks.2
          · intro _ hs; rw [hseed_eq] at hs; cases hs
        · refine safeMemoReal_trialTerms ?_ hb.ct1.2 ?_ t ht_ctx
          · intro u hu; rw [hextra_eq] at hu; cases hu
          · intro seed hs salt hsalt
            rw [hseed_eq] at hs
            have hs_eq := (Option.some.inj hs).symm; subst hs_eq
            rw [hpIk, hmIk]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
            rcases hsalt with rfl | rfl | rfl
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 90) (macBase := 94)
                hb.zero32 hb.seed1 hserA_raw hserB_raw hb.wire1 rfl rfl rfl rfl rfl rfl
                (fun _ => mem_tg90)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 36) (macBase := 41)
                hb.salt1 hb.seed1 hserA_raw hserB_raw hb.wire1 rfl rfl rfl rfl rfl rfl
                (fun _ => mem_tg36)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
            · obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal (base := 96) (macBase := 100)
                hb.salt2 hb.seed1 hserA_raw hserB_raw hb.wire1 rfl rfl rfl rfl rfl rfl
                (fun _ => mem_tg96)
              exact ⟨dck.2, dmk.2, div.2, dmac.2⟩
  · -- Refute `MacTagForgeryOrCollision` on `whisperTrials` for `msg1Clean 64`
    have hγ_mac1 := hb.mac1.1
    have hγ_wire1 := hb.wire1.1
    have hγ_serIkA := hb.serIkA.1
    have hγ_serIkB := hb.serIkB.1
    have hγ_salt1 := hb.salt1.1
    have hγ_salt2 := hb.salt2.1
    have hγ_zero : gamma interp S (gClean g) DY.Spqr.zeroKey = bs_zero32 := hb.zero32.1
    have hγ_selfSeed_eq := hb.selfASeed.1
    have hγ_seed1_eq := hb.seed1.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            hne_self_0, hne_self_1, hne_self_2, hne_self_b2a1, hne_bob_0⟩ := allCleanBytePins_props
    have hγ_recvKey_A : ∀ {k : DY.Bytes},
        (k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) →
        gamma interp S (gClean g) k = lit_saltB2A1 := by
      rintro k (rfl | rfl | rfl)
      · exact hb.spqrRecvKey_A0
      · exact hb.spqrRecvKey_A1
      · exact hb.spqrRecvKey_A2
    have hγ_recvKey_B : ∀ {k : DY.Bytes},
        (k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) →
        gamma interp S (gClean g) k = dagBytes 21 ∨
        gamma interp S (gClean g) k = bs_zero32 := by
      rintro k (rfl | rfl)
      · exact Or.inl hb.spqrRecvKey_B3
      · exact hb.spqrRecvKey_B4
    have halice_mac_ne : ∀ {salt : DY.Bytes},
        (gamma interp S (gClean g) salt = bs_zero32 ∨
         gamma interp S (gClean g) salt = dagBytes 21 ∨
         gamma interp S (gClean g) salt = dagBytes 23 ∨
         gamma interp S (gClean g) salt = lit_saltB2A1) →
        gamma interp S (gClean g)
          (computeMac
            (trMsgKeys salt
              (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey
            stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire) ≠
          gamma interp S (gClean g) (msg1Clean 64).mac := by
      intro salt hsalt_γ heq
      rw [gamma_computeMac_trMsgKeys_real S (gClean g) hReal,
          hγ_selfSeed_eq, hγ_serIkB, hγ_serIkA, hγ_wire1, hγ_mac1] at heq
      rcases hsalt_γ with hs0 | hs1 | hs2 | hsb2a
      · rw [hs0] at heq; exact hne_self_0 heq
      · rw [hs1] at heq; exact hne_self_1 heq
      · rw [hs2] at heq; exact hne_self_2 heq
      · rw [hsb2a] at heq; exact hne_self_b2a1 heq
    have hbob_zero_mac_ne : ∀ {salt : DY.Bytes},
        gamma interp S (gClean g) salt = bs_zero32 →
        gamma interp S (gClean g)
          (computeMac (trMsgKeys salt (kdfCk stA0Clean.cks).2).macKey
            stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire) ≠
          gamma interp S (gClean g) (msg1Clean 64).mac := by
      intro salt hs0 heq
      rw [gamma_computeMac_trMsgKeys_real S (gClean g) hReal,
          hs0, hγ_seed1_eq, hγ_serIkA, hγ_serIkB, hγ_wire1, hγ_mac1] at heq
      exact hne_bob_0 heq
    rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, hmac_eq, _, hne_keys⟩ |
        ⟨ctx, hctx, seed, hseed, k, hk, hmac_eq, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, hdisj⟩
    · rcases hctx_cases ctx hctx with
        ⟨hpIk, hmIk, _, hs_eq, hown⟩ | ⟨_, _, hs_eq⟩ | ⟨hpIk, hmIk, _, hs_eq, hown⟩
      · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq)
        subst hsd
        rw [hpIk, hmIk] at hmac_eq
        exact halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown k hk))))) hmac_eq
      · rw [hs_eq] at hseed; cases hseed
      · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq)
        subst hsd
        rw [hpIk, hmIk] at hmac_eq
        rcases hγ_recvKey_B (hown k hk) with hk21 | hk0
        · exact hne_keys (salt1Clean 64) (by simp)
            (gamma_trMsgKeys_congr_real S (gClean g) hReal _ (hγ_salt1.trans hk21.symm))
        · exact hbob_zero_mac_ne hk0 hmac_eq
    · have hseed_bob : seed = (kdfCk stA0Clean.cks).2 := by
        rcases hctx_cases ctx hctx with
          ⟨hpIk, hmIk, _, hs_eq, hown⟩ | ⟨_, _, hs_eq⟩ | ⟨_, _, _, hs_eq, _⟩
        · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq)
          subst hsd
          rw [hpIk, hmIk] at hmac_eq
          exact False.elim (halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown k hk))))) hmac_eq)
        · rw [hs_eq] at hseed; cases hseed
        · exact Option.some.inj (hseed.symm.trans hs_eq)
      subst hseed_bob
      rcases hctx_cases ctx₀ hctx₀ with
        ⟨hpIk₀, hmIk₀, _, hs₀_eq, hown₀⟩ | ⟨_, _, hs₀_eq⟩ | ⟨_, _, _, hs₀_eq, _⟩
      · have hsd₀ : seed₀ = _ := Option.some.inj (hseed₀.symm.trans hs₀_eq)
        subst hsd₀
        rcases hdisj with ⟨salt₀, hsalt₀, hmac₀⟩ | ⟨peerIk₀, myIk₀, salt₀, w, hmsg_eq, _⟩
        · rw [hpIk₀, hmIk₀] at hmac₀
          rcases List.mem_append.mp hsalt₀ with hown_m | hhon_m
          · exact halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown₀ salt₀ hown_m))))) hmac₀
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhon_m
            rcases hhon_m with rfl | rfl | rfl
            · exact halice_mac_ne (Or.inl hγ_zero) hmac₀
            · exact halice_mac_ne (Or.inr (Or.inl hγ_salt1)) hmac₀
            · exact halice_mac_ne (Or.inr (Or.inr (Or.inl hγ_salt2))) hmac₀
        · have hseed_eq := computeMac_trMsgKeys_seed_inj hmsg_eq
          exact hne_seed (congrArg (gamma interp S (gClean g)) hseed_eq)
      · rw [hs₀_eq] at hseed₀; cases hseed₀
      · have hsd₀ : seed₀ = _ := Option.some.inj (hseed₀.symm.trans hs₀_eq)
        subst hsd₀
        exact hne_seed rfl

private theorem matchesEvents_ss4Clean_vis_eq_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g' : Ghost} {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent}
    {vis₁ : List VisEntry}
    (hp : FitsPins r)
    (hevs : ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] : List CliEvent) =
      evs₁ ++ .run ev :: evs₂)
    (hM : MatchesEvents interp r S g' (setupTrace r) (ss4Clean 64 64) evs₁ vis₁) :
    vis₁ = vis4Clean 64 64 := by
  have no_runRejected_ev0 : ¬ RunRejected ev0 := fun h => h _ rfl
  have no_runRejected_ev1 : ¬ RunRejected ev1 := fun h => h _ ev1_exit_eq_fast
  have no_runRejected_ev2 : ¬ RunRejected ev2 := fun h => h _ ev2_exit_eq_fast
  have no_runRejected_ev3 : ¬ RunRejected ev3 := fun h => h _ ev3_exit_eq_ev2_input
  have hnil_false : ∀ {ids tr s' ss' v'}, s'.cls = .party →
      ¬ MatchesEventsAt interp r S g' ids tr (s' :: ss') [] v' := by
    intro ids tr s' ss' v' hs' hm
    generalize hss_eq : (s' :: ss' : List Step) = ss_all at hm
    generalize hevs_eq : ([] : List CliEvent) = evs_all at hm
    cases hm with
    | nil hinv =>
      subst hss_eq
      have := hinv s' List.mem_cons_self; rw [hs'] at this; cases this
    | run1 _ _ _ => cases hevs_eq
    | run0 _ _ _ => cases hevs_eq
    | env _ _ _ => cases hevs_eq
  unfold MatchesEvents ss4Clean at hM
  rw [setupTrace_eq_of_fits hp] at hM
  cases evs₁ with
  | nil => exact False.elim (hnil_false rfl hM)
  | cons e0 rest0 =>
    simp only [List.cons_append, List.cons.injEq] at hevs
    rcases hevs with ⟨rfl, hevs⟩
    obtain ⟨vis_a, rfl, hM1⟩ := partyStep_matchesEventsAt_run1 rfl no_runRejected_ev0 hM
    rw [s0Clean_runs.2] at hM1
    cases rest0 with
    | nil => exact False.elim (hnil_false rfl hM1)
    | cons e1 rest1 =>
      simp only [List.cons_append, List.cons.injEq] at hevs
      rcases hevs with ⟨rfl, hevs⟩
      obtain ⟨vis_b, rfl, hM2⟩ := partyStep_matchesEventsAt_run1 rfl no_runRejected_ev1 hM1
      rw [(s1Clean_runs 64).2] at hM2
      cases rest1 with
      | nil => exact False.elim (hnil_false rfl hM2)
      | cons e2 rest2 =>
        simp only [List.cons_append, List.cons.injEq] at hevs
        rcases hevs with ⟨rfl, hevs⟩
        obtain ⟨vis_c, rfl, hM3⟩ := partyStep_matchesEventsAt_run1 rfl no_runRejected_ev2 hM2
        rw [(s2Clean_runs 64 64).2] at hM3
        cases rest2 with
        | nil => exact False.elim (hnil_false rfl hM3)
        | cons e3 rest3 =>
          simp only [List.cons_append, List.cons.injEq] at hevs
          rcases hevs with ⟨rfl, hevs⟩
          obtain ⟨vis_d, rfl, hM4⟩ := partyStep_matchesEventsAt_run1 rfl no_runRejected_ev3 hM3
          cases rest3 with
          | nil =>
            generalize hss4 : ([] : List Step) = ss_all at hM4
            generalize hevs4 : ([] : List CliEvent) = evs_all at hM4
            cases hM4 with
            | nil _ => simp [vis4Clean, vis3Clean, List.append_assoc]
            | run1 _ _ _ => cases hevs4
            | run0 _ _ _ => cases hevs4
            | env _ _ _ => cases hevs4
          | cons e4 rest4 =>
            simp only [List.cons_append, List.cons.injEq] at hevs
            rcases hevs with ⟨rfl, hevs⟩
            cases rest4 <;> simp at hevs

public theorem not_readCollisionCli_ss5Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ ReadCollisionCli interp r S (gClean g) (ss5Clean 64 64)
        [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out,
    hevs, hss, _, _, hM, hm_col⟩
  unfold ss5Clean at hss
  cases ss₁ with
  | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
  | cons a0 ss₁ =>
    simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
    cases ss₁ with
    | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
    | cons a1 ss₁ =>
      simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
      cases ss₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at hss; rw [← hss.1] at hm_col; cases hm_col
      | cons a2 ss₁ =>
        simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
        cases ss₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, _⟩
          exact not_stepReadsBobStart_s3Clean_real hReal hp hm_col
        | cons a3 ss₁ =>
          simp only [List.cons_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, hss⟩
          cases ss₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hss; rcases hss with ⟨rfl, _⟩
            dsimp only [s4Clean, StepReadsCollisionOn] at hm_col
            obtain ⟨b, t, _, hsent, hcol⟩ := hm_col
            have hss4 : [s0Clean, s1Clean 64, s2Clean 64, s3Clean] = ss4Clean 64 64 := rfl
            rw [hss4] at hM hsent hcol
            have hvis_eq := matchesEvents_ss4Clean_vis_eq_real hp hevs hM
            subst hvis_eq
            rw [runTrace_ss4Clean hp, DY.Trace.getMessageSentAt_eq_1,
              hat37_tr4Clean] at hsent
            injection hsent with ht; subst ht
            rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp] at hcol
            exact not_recvCollisionOn_c1_of_clean_real hc hReal hSpqr hp hsetup
              (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
              (fun ls hls => by
                rw [storedStates_tr4Clean_eq] at hls
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
                rcases hls with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              (storedSecrets_tr4Clean_eq 64 64)
              (availableStates_tr4Clean_mem 64 64)
              (skippedKeyStored_tr4Clean_only 64 64) hcol
          | cons _ _ =>
            simp at hss

/-! ## 6. Top-Level `ev3`, `ev4`, `ev5` Collision Refutations -/

private theorem matchesEventsAt_prefix_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {evs₁ evs₂ : List CliEvent} :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss (evs₁ ++ evs₂) vis →
      ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAt interp r S g initIds tr ss₁ evs₁ vis₁ := by
  induction evs₁ with
  | nil =>
    intro initIds tr ss vis _
    exact ⟨[], ss, [], vis, rfl, rfl, MatchesEventsAt.nil (fun _ h => nomatch h)⟩
  | cons e evs₁ ih =>
    intro initIds tr ss vis hM
    simp only [List.cons_append] at hM
    cases hM with
    | run1 hinv hrun htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      refine ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, ?_, ?_, MatchesEventsAt.run1 hinv hrun hM₁⟩
      · simp [List.append_assoc]
      · simp [List.append_assoc]
    | run0 hinv hrej htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      refine ⟨_ ++ ss₁, ss₂, vis₁, vis₂, ?_, rfl, MatchesEventsAt.run0 hinv hrej hM₁⟩
      simp [List.append_assoc]
    | env hinv henv htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      refine ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, ?_, ?_, MatchesEventsAt.env hinv henv hM₁⟩
      · simp [List.append_assoc]
      · simp [List.append_assoc]

private theorem stepsWF_prefix_real :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | s :: ss₁, ss₂, tr, ⟨hp, hl, hw⟩ => ⟨hp, hl, stepsWF_prefix_real ss₁ ss₂ (s.next tr) hw⟩

public theorem explains_prefix_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ evs₂ : List CliEvent}
    (hex : Explains interp r S g ss vis (evs₁ ++ evs₂)) :
    ∃ ss₁ vis₁, Explains interp r S g ss₁ vis₁ evs₁ := by
  obtain ⟨hc, hg, ⟨hrlen, hreach, hswf, hfaith⟩, hM⟩ := hex
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := matchesEventsAt_prefix_real hM
  refine ⟨ss₁, vis₁, hc, ?_, ⟨hrlen, hreach, stepsWF_prefix_real ss₁ ss₂ _ hswf, ?_⟩, hM₁⟩
  · refine ⟨fun v hv => hg.1 v (List.mem_append_left _ hv), hg.2.1,
      fun v hv => hg.2.2 v (List.mem_append_left _ hv)⟩
  · intro i j si sj p k b hij hi hj hli hoki hlj
    obtain ⟨hi_lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hi' : (ss₁ ++ ss₂)[i]? = some si := by rwa [List.getElem?_append_left hi_lt]
    have hj' : (ss₁ ++ ss₂)[j]? = some sj := by rwa [List.getElem?_append_left hj_lt]
    have htake : (ss₁ ++ ss₂).take i = ss₁.take i :=
      List.take_append_of_le_length (Nat.le_of_lt hi_lt)
    exact hfaith i j si sj p k b hij hi' hj' hli (by rwa [htake]) hlj

public theorem not_readCollisionCli_ev012_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g' : Ghost} {ss' : List Step} :
    ¬ ReadCollisionCli interp r S g' ss' [.run ev0, .run ev1, .run ev2] := by
  rintro ⟨evs₁, ev, evs₂, _, _, _, _, _, hev_eq, _, ⟨peer, hcmd⟩, _⟩
  have hmem : CliEvent.run ev ∈ ([.run ev0, .run ev1, .run ev2] : List CliEvent) := by
    rw [hev_eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hmem
  rcases hmem with rfl | rfl | rfl <;> cases hcmd

set_option linter.constructorNameAsVariable false

public section

theorem bs_serIkA_eq_dag28 : bs_serIkA = dagBytes 28 :=
  allCleanBytePins_props.2.2.2.1

theorem bs_serIkB_eq_dag31 : bs_serIkB = dagBytes 31 :=
  allCleanBytePins_props.2.2.2.2.1

theorem not_nextEventCollides_ev3_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2] ev3 := by
  have hp := fitsPins_of_realPinned hf
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  intro hcol
  have hcmd : ev3.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  obtain ⟨_, hbody⟩ := hcol
  cases hin : ev3.input with
  | nil =>
    have hparse := parsePreKeyWire_ev3
    rw [hin] at hparse; cases hparse
  | cons tag body =>
    rw [hin] at hbody
    dsimp only at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_eq, hbranch⟩
    · have hne : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
        have hw := runWrapped_ev3
        unfold runWrapped at hw; rw [hcmd, hin] at hw; simpa [bne_iff_ne] using hw
      exact hne htag
    · have hp_c2 : p = p_c2 := by
        have hp3 := parsePreKeyWire_ev3
        rw [hin] at hp3; exact Option.some.inj (hp_eq.symm.trans hp3)
      subst hp_c2
      have hnb := (noBobBefore3_of_explains_ev012_real hp.hb hex).2
      rcases hbranch with ⟨hkb, _⟩ | ⟨_, hpre⟩
      · exact hnb hkb
      · have hall := hpre.2
        obtain ⟨hexClean, hrepClean⟩ := explains_clean_ev012_real hc hReal hSpqr hp hex
        rw [← hin] at hall
        exact not_bobSessionStartCollides_c2_real hc hReal hSpqr hp hex.1
          (hall (gClean g) (ss3Clean 64 64) (vis3Clean 64 64)
            hexClean not_readCollisionCli_ev012_real _ hrepClean)

theorem not_nextEventCollides_ev4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3] ev4 := by
  have hp := fitsPins_of_realPinned hf
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  intro hcol
  have hcmd : ev4.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  obtain ⟨_, hbody⟩ := hcol
  cases hin : ev4.input with
  | nil =>
    have hparse := parsePreKeyWire_ev4
    rw [hin] at hparse; cases hparse
  | cons tag body =>
    rw [hin] at hbody
    dsimp only at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_eq, hbranch⟩
    · have hne : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
        have hw := runWrapped_ev4
        unfold runWrapped at hw; rw [hcmd, hin] at hw; simpa [bne_iff_ne] using hw
      exact hne htag
    · have hp_c1 : p = p_c1 := by
        have hp4 := parsePreKeyWire_ev4
        rw [hin] at hp4; exact Option.some.inj (hp_eq.symm.trans hp4)
      subst hp_c1
      have hkb := knownBaseKeyOn_of_explains_ev0123_real hp.ha hp.hb hex
      rcases hbranch with ⟨_, hsig⟩ | ⟨hnkb, _⟩
      · obtain ⟨_, _, hex₀⟩ := explains_prefix_real
          (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hex
        have hex4 := explains_clean_ev0123_real hc hReal hSpqr hp hex₀
        have hex5 := explains_clean_ev01234_real hc hReal hSpqr hp hex₀
        have hrep4 : m1Clean 64 ∈ recvRepresentationsOn iw.1 S (gClean g)
            (runTrace r (ss4Clean 64 64)) p_c1.message := by
          rw [runTrace_ss4Clean hp]
          exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex₀.1
            (attackerKnows_c1_tr4Clean 64 64)
        have hno_recv : ¬ RecvCollisionOn iw.1 r S (gClean g)
            (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
            (honestSaltsOf r (ss4Clean 64 64)) (m1Clean 64) := by
          rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp]
          exact not_recvCollisionOn_c1_of_clean_real hc hReal hSpqr hp hex₀.1
            (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
            (fun ls hls => by
              rw [storedStates_tr4Clean_eq] at hls
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
              rcases hls with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (storedSecrets_tr4Clean_eq 64 64)
            (availableStates_tr4Clean_mem 64 64)
            (skippedKeyStored_tr4Clean_only 64 64)
        have ⟨_, hsig_all⟩ := hsig.2.2
        rcases hsig_all (gClean g) (ss4Clean 64 64) (vis4Clean 64 64)
            hex4 (not_readCollisionCli_ss4Clean_real hReal hp) with hall | ⟨_, himp⟩
        · rcases hall (m1Clean 64) hrep4 with hrc | hrsc
          · exact hno_recv hrc
          · rw [runTrace_ss4Clean hp] at hrsc
            exact not_reselectCollisionOn_c1_real hc hReal hSpqr hp hex₀.1
              (availableStates_tr4Clean_mem 64 64)
              (skippedKeyStored_tr4Clean_only 64 64) hrsc
        · refine hno_recv (himp (m1Clean 64) hrep4 ?_)
          refine ⟨[], s4Clean, 37, gClean g, vis5Clean 64 64,
            fun _ h => False.elim (List.not_mem_nil h), rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
          · rw [List.map_nil, List.append_nil, runTrace_ss4Clean hp,
              DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]
          · have hss5 : ss4Clean 64 64 ++ [].map Step.network ++ [s4Clean] = ss5Clean 64 64 := rfl
            have hev4 : ([.run ev0, .run ev1, .run ev2, .run ev3] : List CliEvent) ++ [.run ev4] =
                [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := rfl
            rw [hss5, hev4]
            exact hex5
      · exact hnkb hkb

theorem not_nextEventCollides_ev5_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] ev5 := by
  have hp := fitsPins_of_realPinned hf
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  intro hcol
  have hcmd : ev5.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  obtain ⟨_, hbody⟩ := hcol
  cases hin : ev5.input with
  | nil =>
    have hparse := parsePreKeyWire_ev5
    rw [hin] at hparse; cases hparse
  | cons tag body =>
    rw [hin] at hbody
    dsimp only at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_eq, hbranch⟩
    · have hne : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
        have hw := runWrapped_ev5
        unfold runWrapped at hw; rw [hcmd, hin] at hw; simpa [bne_iff_ne] using hw
      exact hne htag
    · have hp_c1 : p = p_c1 := by
        have hp5 := parsePreKeyWire_ev5
        rw [hin] at hp5; exact Option.some.inj (hp_eq.symm.trans hp5)
      subst hp_c1
      have hkb := knownBaseKeyOn_of_explains_ev01234_real hp.ha hp.hb hex
      rcases hbranch with ⟨_, hsig⟩ | ⟨hnkb, _⟩
      · obtain ⟨_, _, hex₀⟩ := explains_prefix_real
          (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3, .run ev4]) hex
        have hex5 := explains_clean_ev01234_real hc hReal hSpqr hp hex₀
        have hrep5 : m1Clean 64 ∈ recvRepresentationsOn iw.1 S (gClean g)
            (runTrace r (ss5Clean 64 64)) p_c1.message := by
          rw [runTrace_ss5Clean hp]
          exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex₀.1
            (attackerKnows_c1_tr5Clean 64 64)
        have hno_recv : ¬ RecvCollisionOn iw.1 r S (gClean g)
            (runTrace r (ss5Clean 64 64)) (vis5Clean 64 64)
            (honestSaltsOf r (ss5Clean 64 64)) (m1Clean 64) := by
          rw [runTrace_ss5Clean hp, honestSaltsOf_ss5Clean hp]
          exact not_recvCollisionOn_c1_of_clean_real hc hReal hSpqr hp hex₀.1
            (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64)
            (fun ls hls => by
              rw [storedStates_tr5Clean_eq] at hls
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
              exact hls)
            (storedSecrets_tr5Clean_eq 64 64)
            (availableStates_tr5Clean_mem 64 64)
            (skippedKeyStored_tr5Clean_only 64 64)
        have hno_read := not_readCollisionCli_ss5Clean_real hc hReal hSpqr hp hex₀.1
        have ⟨_, hsig_all⟩ := hsig.2.2
        rcases hsig_all (gClean g) (ss5Clean 64 64) (vis5Clean 64 64) hex5 hno_read
            with hall | ⟨⟨_, _, hAcc⟩, _⟩
        · rcases hall (m1Clean 64) hrep5 with hrc | hrsc
          · exact hno_recv hrc
          · rw [runTrace_ss5Clean hp] at hrsc
            exact not_reselectCollisionOn_c1_real hc hReal hSpqr hp hex₀.1
              (availableStates_tr5Clean_mem 64 64)
              (skippedKeyStored_tr5Clean_only 64 64) hrsc
        · obtain ⟨_, _, _, g₁, vis₁, _, _, _, _, _, hex_full⟩ := hAcc
          have htr_eq :
              ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] : List CliEvent) ++ [.run ev5] =
                trace := rfl
          rw [htr_eq] at hex_full
          exact not_explains_trace_real hp.ha hp.hb S g₁ _ vis₁ hex_full
      · exact hnkb hkb

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
