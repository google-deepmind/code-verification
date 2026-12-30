/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Core.V5
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolySortedSet
import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecAdd
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecMsg
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Spqr.RawVecBase
import GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-! # Location-Aware `EkSentCt1Received::recv_ct2_chunk` & `States::recv` Panics (`Cli.LinkSpqrPanicsEkCt2`)
Pure `BOk` panic classification and `AbiCallOk` contracts under `CliPanicLocContracts` for
[LibsignalBinary](../../../README.md). -/
set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac Entails MachineRegs SepPersistent SepProp ptsTo ptsToU8 ptsToU64 ptsToUninit sepConj_assoc sepConj_elim_left pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_relocs fnSpecAt_of_abiCallOk_conseq)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (AllocaId Val V4CallSpec wpBlockTerm wpFnTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AtomCalleeDesc arm64V4Arch allocaRes readCallConvArgs readCallConvRets)
open ProofLib.Arm64.V4.Bridges (abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecMinNonZeroCap rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec doReserveGrowSpec)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk PolyDecoder Authenticator States Message StatesResult V1Recv MlKem CIPHERTEXT1_SIZE CIPHERTEXT2_SIZE HEADER_SIZE ENCAPSULATION_KEY_SIZE ENCAPSULATION_STATE_SIZE DECAPSULATION_KEY_SIZE AUTHENTICATOR_MACSIZE sckaKeyInfoPrefix u64ToBeBytes hkdfMaxOkmLen hkdfToSliceUnchecked hkdfToVec_of_le compare_prefix bytesToVector? encaps2 decaps expectDecoderNew expectEncodeBytes swapAdjacentPairs liftSpqrPanic spqrPolyApi spqrAuthApi flipEndiannessOfEncapsulationStateBytes flip_endianness_of_encapsulation_state potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk DecWF BOk st_decFresh st_encNew st_decAdd st_decMsg)
open LibsignalBinary.Proofs.Runtime.Defs (panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicConstAtSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym spqrAuthUpdateSym spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym extLibcruxHmacSym extMlKemDecapsSym SpqrByteVecOwn ChunkOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_authenticatorOwn relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (addChunk_eq_ok)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (decodedMessage_exists_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf StatesWf StatesRootKeyMaxOk optAllocPhysCost optAllocSlotsCost cap_ne_niche_words ekSentCt1RecvRecvCt2ChunkAtom statesRecvJtAtom ctLabelAtom sckaLabelAtom zeroSalt32Atom ctLabelAtom_bytes sckaLabelAtom_bytes zeroSalt32Atom_bytes sliceConcatAtom isNonZeroAtom hkdfToSliceAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps isNonZeroCallSpec sliceConcat2CallSpec sliceConcat3CallSpec hkdfToSliceCallSpec authUpdateCallSpec polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec mlKemDecapsCallSpec libcruxHmacSha256CallSpec freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (maxUpTo le_maxUpTo)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (polyDecoder_prepare_drop leBytes64_rev64_eq_u64ToBeBytes u64ToBeBytes_eq_toBEBytes8 hkdfToSliceUnchecked_length authUpdate_lengths)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper (spqrByteVecOwn_eq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 (ekSentCt1PhysNeed ekSentCt1SlotsNeed ekSentCt1MidSN)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (open_chunkedEkSentCt1ReceivedOwn)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx cliSpqrPanic_loc_contexts panicConstAddAt_of_loc')
open GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp (spqrRecvCt2Chunk_cc spqrRecvCt2Chunk_ccTable spqrRecvCt2Chunk_hints spqrRecvCt2Chunk_l2 spqrRecvCt2Chunk_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (spqrStatesRecv_cc spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l2 spqrStatesRecv_lowerSoundWith)

attribute [local irreducible] hkdfToSliceUnchecked hmacWith word64OfBytesLE word128OfBytesLE

private theorem decoderRecvWf_of_decWF {n : Nat} {d : PolyDecoder} (hd : DecWF n d) (hmax : 2 * n ≤ MAX_MALLOC_REQ) : DecoderRecvWf d := ⟨fun _ hs => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs; exact List.pairwise_map.mp (hd.2.2 j hj), hd.1 ▸ hmax⟩

theorem statesWf_of_bok {F : ShaCompress} {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOk st) : StatesWf st := by
  cases st with
  | keysUnsampled _ | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ | ct2Sampled _ => trivial
  | headerSent _ | ct1Sampled _ => exact decoderRecvWf_of_decWF hbok.2.2.2 (by decide)
  | ekSentCt1Received _ | headerReceived _ | ct1Acknowledged _ => exact decoderRecvWf_of_decWF hbok.2.2 (by decide)
  | noHeaderReceived _ => exact decoderRecvWf_of_decWF hbok.2 (by decide)

theorem statesRootKeyMaxOk_of_bok {F : ShaCompress} {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOk st) : StatesRootKeyMaxOk st := by
  cases st with
  | ekSentCt1Received _ => dsimp only [StatesRootKeyMaxOk]; rw [hbok.1.1]; decide
  | _ => trivial

private theorem swapAdjacentPairs_length : ∀ xs : List (BitVec 8), (swapAdjacentPairs xs).length = xs.length
  | [] | [_] => rfl
  | _ :: _ :: rest => by simp [swapAdjacentPairs, swapAdjacentPairs_length rest]

private theorem encaps2_ok_of_lengths (K : MlKem) {ek es : List (BitVec 8)} (hek : ek.length = ENCAPSULATION_KEY_SIZE) (hes : es.length = ENCAPSULATION_STATE_SIZE) : ∃ ct2, encaps2 K ek es = .ok ct2 ∧ ct2.length = 128 := by
  have hfix : ∃ optEs, potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 es = .ok optEs ∧ (optEs.getD es).length = ENCAPSULATION_STATE_SIZE := by
    unfold potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275; have hne : (es.length != ENCAPSULATION_STATE_SIZE) = false := bne_eq_false_iff_eq.mpr hes; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hfl : CryptoVerification.LibsignalSpqrV1.issue1275NeedsFlip (List.take (2080 - 32 - 1536) (List.drop 1536 es)) = true
    · simp only [hfl, ↓reduceIte]; unfold flip_endianness_of_encapsulation_state
      have hbad : (es.length % 2 != 0 || !(es.length > 32)) = false := by rw [hes]; decide
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      refine ⟨_, rfl, ?_⟩; dsimp only [Option.getD, flipEndiannessOfEncapsulationStateBytes]
      rw [List.length_append, swapAdjacentPairs_length, List.length_take, List.length_drop, hes]; decide
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨none, rfl, hes⟩
  obtain ⟨optEs, hfix_eq, hes'_len⟩ := hfix; unfold encaps2; rw [hfix_eq]; dsimp only [Bind.bind, Except.bind, bytesToVector?, ENCAPSULATION_STATE_SIZE, ENCAPSULATION_KEY_SIZE] at hes'_len hek ⊢; simp only [hes'_len, hek, ↓reduceDIte]; exact ⟨_, rfl, List.Vector.toList_length _⟩

private theorem send_ct2_ok_of_ucOk (F : ShaCompress) (K : MlKem) (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)) (hauth : AuthOk u.auth) (huc : CryptoVerification.SpqrV1Sync.Codec.UcOk.ctCt1SentEkReceived u) :
    ∃ u' ct2 mac enc, u.send_ct2 K = .ok (u', ct2, mac) ∧ CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc := by
  obtain ⟨hes, hct1, hek⟩ := huc; obtain ⟨ct2, hct2, hct2_len⟩ := encaps2_ok_of_lengths K hek hes
  have hmac_ok := Authenticator.macCt_of_lt F u.auth u.epoch (u.ct1 ++ ct2) (by rw [hauth.2]; decide) (by
    have h1 : Authenticator.ctLabel.length = 35 := by decide
    have h2 : (toBEBytes 8 u.epoch).length = 8 := by simp [toBEBytes]
    rw [List.length_append, List.length_append, List.length_append, h1, h2, hct1, hct2_len]; decide)
  let mac := u.auth.macCtUnchecked F u.epoch (u.ct1 ++ ct2)
  have hmac_len : mac.length = 32 := Authenticator.length_macCtUnchecked F u.auth u.epoch (u.ct1 ++ ct2); obtain ⟨enc, henc, _⟩ := st_encNew (ct2 ++ mac) (by rw [List.length_append, hct2_len, hmac_len]) (by rw [List.length_append, hct2_len, hmac_len]; decide)
  refine ⟨{ epoch := u.epoch, auth := u.auth }, ct2, mac, enc, ?_, ?_⟩
  · unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2
    dsimp only [spqrAuthApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError]; rw [hct2]; dsimp only; rw [hmac_ok]
  · dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder, expectEncodeBytes, spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError]; rw [henc]

private theorem epoch_eq_of_not_gt_lt {a b : Epoch} (h1 : ¬ a > b) (h2 : ¬ a < b) : a = b := by apply BitVec.eq_of_toNat_eq; rw [gt_iff_lt, BitVec.lt_def] at h1; rw [BitVec.lt_def] at h2; omega

private theorem guard_epoch_eq {α : Type} {P : Prop} {me se : Epoch} {okVal sameBr : StatesResult α} (hp : StatesResult.isPanic (if me > se then .error (.err (.epochOutOfRange me)) else if me < se then okVal else sameBr) = true) (hok : StatesResult.isPanic okVal = false) (hk : me = se → StatesResult.isPanic sameBr = true → P) : P := by
  split_ifs at hp with hgt hlt
  · cases hp
  · rw [hok] at hp; cases hp
  · exact hk (epoch_eq_of_not_gt_lt hgt hlt) hp

private theorem dec_step_ok {n : Nat} {d : PolyDecoder} (hd : DecWF n d) (hmax : 2 * n ≤ MAX_MALLOC_REQ) (chunk : Chunk) : ∃ dec1 optMsg, d.addChunk chunk = .ok dec1 ∧ DecWF n dec1 ∧ dec1.decodedMessage = .ok optMsg := by
  have hadd := addChunk_eq_ok d chunk hd.2.1; have hwf1 := st_decAdd n d _ chunk hd hadd; obtain ⟨optMsg, hdm⟩ := decodedMessage_exists_ok hwf1.2.1 (decoderRecvWf_of_decWF hwf1 hmax).1 (by rw [hwf1.1]; exact hmax)
  exact ⟨_, optMsg, hadd, hwf1, hdm⟩

private theorem uc_recv_ek_ct2_cases (F : ShaCompress) (K : MlKem) (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F)) (hauth : AuthOk uc.auth) (huc : CryptoVerification.SpqrV1Sync.Codec.UcOk.ctCt1Sent uc) (decoded : List (BitVec 8)) (hek_len : decoded.length = ENCAPSULATION_KEY_SIZE) :
    (∃ err, uc.recv_ek K uc.epoch decoded = .error (.err err)) ∨
    (∃ uc1 u2 ct2 mac enc, uc.recv_ek K uc.epoch decoded = .ok uc1 ∧ uc1.send_ct2 K = .ok (u2, ct2, mac) ∧ CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc) := by
  unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
  by_cases hpk : CryptoVerification.LibsignalSpqrV1.ek_matches_header K decoded uc.hdr = true
  · obtain ⟨u2, ct2, mac, enc, hsct2, henc2⟩ := send_ct2_ok_of_ucOk F K { epoch := uc.epoch, auth := uc.auth, es := uc.es, ct1 := uc.ct1, ek := decoded } hauth ⟨huc.2.1, huc.2.2, hek_len⟩
    exact Or.inr ⟨_, u2, ct2, mac, enc, by simp [hpk], hsct2, henc2⟩
  · exact Or.inl ⟨.erroneousDataReceived, by simp [hpk]⟩

/-- Under `BOk st`, `States.recv K st msg` panics only on `.ekSentCt1Received` at `u64::MAX`. -/
theorem states_recv_panic_cases_of_bok {F : ShaCompress} {K : MlKem} {st : States spqrPolyApi (spqrAuthApi F)} {msg : Message spqrPolyApi} (hbok : BOk st) (hp : (st.recv K msg).isPanic = true) :
    ∃ (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)) (chunk : Chunk) (dec1 : PolyDecoder) (decoded : List (BitVec 8)) (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128),
      st = .ekSentCt1Received s ∧ s.uc.epoch = BitVec.allOnes 64 ∧ msg = { epoch := s.uc.epoch, payload := .ct2 chunk } ∧
      s.uc.auth.rootKey.length = 32 ∧ s.uc.auth.macKey.length = 32 ∧ s.uc.dk.length = 2400 ∧ s.uc.ct1.length = 960 ∧
      dkVec.toList = s.uc.dk ∧ ct1Vec.toList = s.uc.ct1 ∧ ct2Vec.toList = decoded.take 128 ∧
      DecoderRecvWf s.receiving_ct2 ∧ s.receiving_ct2.ptsNeeded = 80 ∧ s.receiving_ct2.addChunk chunk = .ok dec1 ∧
      dec1.decodedMessage = .ok (some decoded) ∧ decoded.length = 160 ∧
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := s.uc.auth.update F s.uc.epoch ss
      let computedMac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 s.uc.epoch ++ (s.uc.ct1 ++ decoded.take 128))).take 32
      (compare_prefix (decoded.drop 128) computedMac != 0#8) = false := by
  rcases msg with ⟨ep, pay⟩
  cases st <;> dsimp only [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch] at hp
  case keysUnsampled | headerReceived => split_ifs at hp <;> cases hp
  case keysSampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct1 chunk =>
      obtain ⟨_, ⟨_, hek_len⟩, _⟩ := hbok; obtain ⟨d0, hd0, hwf0⟩ := st_decFresh CIPHERTEXT1_SIZE (by decide); have hadd := addChunk_eq_ok d0 chunk hwf0.2.1; obtain ⟨enc, henc, _⟩ := st_encNew state.uc.ek (by rw [hek_len]; rfl) (by rw [hek_len]; decide)
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.recv_ct1_chunk CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.send_ek expectDecoderNew expectEncodeBytes at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hd0] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hadd] at hp'; dsimp only at hp'; rw [henc] at hp'; cases hp'
    | _ => cases hp'
  case headerSent state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct1 chunk =>
      obtain ⟨_, optMsg, hadd, _, hdm⟩ := dec_step_ok hbok.2.2.2 (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.recv_ct1_chunk CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.recv_ct1 at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hdm] at hp'; dsimp only at hp'
      cases optMsg with | none => cases hp' | some _ => dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; cases hp'
    | _ => cases hp'
  case ct1Received state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct2 chunk =>
      obtain ⟨d0, hd0, hwf0⟩ := st_decFresh (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) (by decide); have hadd := addChunk_eq_ok d0 chunk hwf0.2.1
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.recv_ct2_chunk expectDecoderNew at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hd0] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hadd] at hp'; cases hp'
    | _ => cases hp'
  case noHeaderReceived state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | hdr chunk =>
      obtain ⟨hauth, hdec⟩ := hbok; obtain ⟨_, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hp'
      dsimp only [spqrPolyApi, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte, Except.mapError] at hp'; rw [hdm] at hp'; dsimp only [Except.mapError] at hp'
      cases optMsg with
      | none => cases hp'
      | some hdrFull =>
        have hlen96 : hdrFull.length = 96 := st_decMsg 48 _ hdrFull hwf1 hdm; have hnlt : ¬ hdrFull.length < HEADER_SIZE := by rw [hlen96]; decide
        have hvhdr := Authenticator.verifyHdr_eq_ok_prefix F state.uc.auth state.uc.epoch (hdrFull.take HEADER_SIZE) (hdrFull.drop HEADER_SIZE) (by rw [hauth.2]; decide) (by
            rw [List.length_append, List.length_append, (by decide : Authenticator.hdrLabel.length = 33), (by simp [toBEBytes] : (toBEBytes 8 state.uc.epoch).length = 8), (by rw [List.length_take, hlen96]; decide : (hdrFull.take HEADER_SIZE).length = 64)]; decide) (by rw [List.length_drop, hlen96]; decide)
        obtain ⟨dEk, hdEk, _⟩ := st_decFresh ENCAPSULATION_KEY_SIZE (by decide)
        unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.recv_header at hp'
        dsimp only [spqrPolyApi, spqrAuthApi] at hp'; unfold Authenticator.verifyHdrError at hp'
        dsimp only [liftSpqrPanic, Bind.bind, Except.bind, Except.map, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
        simp only [hnlt, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hdEk, hvhdr] at hp'
        rcases hvh : state.uc.auth.verifyHdr_prefix F state.uc.epoch (hdrFull.take HEADER_SIZE) (hdrFull.drop HEADER_SIZE) with _ | ⟨⟩ <;> rw [hvh] at hp' <;> cases hp'
    | _ => cases hp'
  case ct1Sampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    have hno : ∀ (chunk : spqrPolyApi.Chunk) (ack : Bool), (state.recv_ek_chunk K state.uc.epoch chunk ack).isPanic = true → False := by
      intro chunk ack hpan; obtain ⟨hauth, huc, _, hdec⟩ := hbok; obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      have hadd' : spqrPolyApi.add_chunk state.receiving_ek chunk = .ok dec1 := by dsimp [spqrPolyApi]; rw [hadd]; rfl
      have hdm' : spqrPolyApi.decoded_message dec1 = .ok optMsg := by dsimp [spqrPolyApi]; rw [hdm]; rfl
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk at hpan
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hpan
      rw [hadd'] at hpan; dsimp only at hpan; rw [hdm'] at hpan; dsimp only at hpan
      cases optMsg with
      | none => cases ack <;> cases hpan
      | some decoded =>
        dsimp only at hpan; rcases uc_recv_ek_ct2_cases F K state.uc hauth huc decoded (st_decMsg 576 _ decoded hwf1 hdm) with ⟨_, he⟩ | ⟨_, _, _, _, _, he, hs2, henc2⟩
        · rw [he] at hpan; cases hpan
        · rw [he] at hpan; dsimp only at hpan; cases ack
          · cases hpan
          · rw [hs2] at hpan; dsimp only at hpan; rw [henc2] at hpan; cases hpan
    cases pay with
    | ek chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk false with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk false (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | ekCt1Ack chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk true with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk true (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | _ => cases hp'
  case ekReceivedCt1Sampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep; obtain ⟨_, _, _, _, hsct2, henc2⟩ := send_ct2_ok_of_ucOk F K state.uc hbok.1 hbok.2.1
    split_ifs at hp'
    · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at hp'
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'; rw [bne_self_eq_false, hsct2] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [henc2] at hp'; cases hp'
    · cases hp'
  case ct1Acknowledged state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    have hno : ∀ chunk : spqrPolyApi.Chunk, (state.recv_ek_chunk K state.uc.epoch chunk).isPanic = true → False := by
      intro chunk hpan; obtain ⟨hauth, huc, hdec⟩ := hbok; obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      have hadd' : spqrPolyApi.add_chunk state.receiving_ek chunk = .ok dec1 := by dsimp [spqrPolyApi]; rw [hadd]; rfl
      have hdm' : spqrPolyApi.decoded_message dec1 = .ok optMsg := by dsimp [spqrPolyApi]; rw [hdm]; rfl
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at hpan
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hpan
      rw [hadd'] at hpan; dsimp only at hpan; rw [hdm'] at hpan; dsimp only at hpan
      cases optMsg with
      | none => cases hpan
      | some decoded =>
        dsimp only at hpan; rcases uc_recv_ek_ct2_cases F K state.uc hauth huc decoded (st_decMsg 576 _ decoded hwf1 hdm) with ⟨_, he⟩ | ⟨_, _, _, _, _, he, hs2, henc2⟩
        · rw [he] at hpan; cases hpan
        · rw [he] at hpan; dsimp only at hpan; rw [hs2] at hpan; dsimp only at hpan; rw [henc2] at hpan; cases hpan
    cases pay with
    | ek chunk | ekCt1Ack chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | _ => cases hp'
  case ct2Sampled state =>
    by_cases hgt : ep > state.uc.epoch
    · simp only [hgt, ↓reduceIte] at hp; by_cases heq1 : (ep == state.uc.epoch + 1#64) = true
      · have hmax_ne : state.uc.epoch ≠ BitVec.allOnes 64 := by
          intro heq; change state.uc.epoch < ep at hgt; rw [heq, BitVec.lt_def] at hgt
          have := ep.isLt; have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
          omega
        have hmax_beq : (state.uc.epoch == BitVec.allOnes 64) = false := beq_false_of_ne hmax_ne; have hnext_eq : (state.uc.epoch + 1#64 != ep) = false := bne_eq_false_iff_eq.mpr (beq_iff_eq.mp heq1).symm
        unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.recv_next_epoch CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.recv_next_epoch at hp
        simp only [heq1, hmax_beq, hnext_eq, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hp; cases hp
      · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    · simp only [hgt, ↓reduceIte] at hp; cases hp
  case ekSentCt1Received s =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct2 chunk =>
      obtain ⟨⟨hrk_len, hmk_len⟩, ⟨hdk_len, hct1_len⟩, hdec⟩ := hbok; have hwf_s : DecoderRecvWf s.receiving_ct2 := decoderRecvWf_of_decWF hdec (by decide); obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk at hp'
      dsimp only [spqrPolyApi, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte, Except.mapError] at hp'; rw [hdm] at hp'; dsimp only [Except.mapError] at hp'
      cases optMsg with
      | none => cases hp'
      | some decoded =>
        have hdec160 : decoded.length = 160 := st_decMsg 80 dec1 decoded hwf1 hdm; have hnlt128 : ¬ decoded.length < CIPHERTEXT2_SIZE := by rw [hdec160]; decide
        have hct2_len : (decoded.take 128).length = 128 := by rw [List.length_take, hdec160]; decide
        let dkVec : List.Vector (BitVec 8) 2400 := ⟨s.uc.dk, hdk_len⟩; let ct1Vec : List.Vector (BitVec 8) 960 := ⟨s.uc.ct1, hct1_len⟩; let ct2Vec : List.Vector (BitVec 8) 128 := ⟨decoded.take 128, hct2_len⟩
        have hdecaps : decaps K s.uc.dk s.uc.ct1 (decoded.take 128) = .ok (K.decaps dkVec ct1Vec ct2Vec).toList := by unfold decaps bytesToVector?; dsimp only [CIPHERTEXT1_SIZE, CIPHERTEXT2_SIZE, DECAPSULATION_KEY_SIZE] at hct1_len hct2_len hdk_len ⊢; simp only [hct1_len, hct2_len, hdk_len, ↓reduceDIte]; rfl
        let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList; let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
        have hhkdf := hkdfToVec_of_le F (List.replicate 32 0#8) ss0 info (okmLen := 32) (by decide)
        let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32; let auth' := s.uc.auth.update F s.uc.epoch ss
        have ⟨_, hmk'_len⟩ := authUpdate_lengths F s.uc.auth s.uc.epoch ss
        have hvct := Authenticator.verifyCt_eq_ok_prefix F auth' s.uc.epoch (s.uc.ct1 ++ decoded.take 128) (decoded.drop 128) (by rw [hmk'_len]; decide) (by
            rw [List.length_append, List.length_append, List.length_append, (by decide : Authenticator.ctLabel.length = 35), (by simp [toBEBytes] : (toBEBytes 8 s.uc.epoch).length = 8), hct1_len, hct2_len]; decide) (by rw [List.length_drop, hdec160])
        unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.recv_ct2 at hp'
        dsimp only [CIPHERTEXT2_SIZE] at hnlt128 hp'; dsimp only [spqrAuthApi] at hp'; unfold Authenticator.verifyCtError at hp'
        dsimp only [liftSpqrPanic, Bind.bind, Except.bind, Except.map, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
        simp only [Bool.false_eq_true, ↓reduceIte, hnlt128] at hp'
        rw [hdecaps] at hp'; dsimp only at hp'; rw [hhkdf] at hp'; dsimp only [CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked] at hp'; rw [hvct] at hp'; dsimp only at hp'
        let computedMac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 s.uc.epoch ++ (s.uc.ct1 ++ decoded.take 128))).take 32
        have hvpref : auth'.verifyCt_prefix F s.uc.epoch (s.uc.ct1 ++ decoded.take 128) (decoded.drop 128) = (if compare_prefix (decoded.drop 128) computedMac != 0#8 then .error .invalidCtMac else .ok ()) := rfl
        rw [hvpref] at hp'; by_cases hcmp : (compare_prefix (decoded.drop 128) computedMac != 0#8) = true
        · rw [hcmp] at hp'; cases hp'
        · simp only [Bool.not_eq_true] at hcmp
          by_cases hov : s.uc.epoch = BitVec.allOnes 64
          · exact ⟨s, chunk, dec1, decoded, dkVec, ct1Vec, ct2Vec, rfl, hov, rfl, hrk_len, hmk_len, hdk_len, hct1_len, rfl, rfl, rfl, hwf_s, hdec.1, hadd, hdm, hdec160, hcmp⟩
          · have hov_beq : (s.uc.epoch == BitVec.allOnes 64) = false := beq_false_of_ne hov
            obtain ⟨dHdr, hdHdr, _⟩ := st_decFresh (HEADER_SIZE + AUTHENTICATOR_MACSIZE) (by decide)
            unfold expectDecoderNew at hp'
            simp only [hcmp, hov_beq, hdHdr, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Bool.false_eq_true, ↓reduceIte] at hp'
            cases hp'
    | _ => cases hp'

/-! ## 2. `ekSentCt1RecvCt2PanicSpec` & `ek_sent_ct1_recv_ct2_panic_loc_ok` -/

/-- Stack requirement of `EkSentCt1Received::recv_ct2_chunk` on its epoch-overflow panic path. -/
@[expose] def ekSentCt1PanicStackNeed {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat := 0x9c0 + Nat.max PANIC_HOOK_STACK (Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps))))

/-- AAPCS64 panic contract for `ekSentCt1RecvRecvCt2ChunkAtom`. -/
@[expose] def ekSentCt1RecvCt2PanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (abortPre : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧ BOk (.ekSentCt1Received self) ∧ (States.recv K (.ekSentCt1Received self) { epoch := epoch, payload := .ct2 chunk }).isPanic = true ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1f8 ∗ ChunkedEkSentCt1ReceivedOwn block selfPtr .full self ∗
    ChunkOwn chunkPtr dqChunk chunk ∗ heap physAvail slotsAvail ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames ekSentCt1RecvCt2PanicSpec

attribute [local simp] ekSentCt1RecvCt2PanicSpec_frameX16 ekSentCt1RecvCt2PanicSpec_frameX30

private def v4Abi0 (ccId : ProofLib.V4.CallConvId)
    (cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => |==> abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    ⌜rets.length = cc.retLocs.length⌝ ∗
    abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs args) {}

private def v4Abi1 (ccId : ProofLib.V4.CallConvId)
    (cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => |==> abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs args)
  post := fun args rets => match rets with
    | [.int .w64 rv] =>
        abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs args)
          { ({} : MachineRegs) with x0 := rv }
    | _ => ⌜False⌝

private theorem callSig_flavor_sysv {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc}
    {stackNeed : Nat} {sig : AtomSep.ABI.V2.CallSig}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc stackNeed .sysv = some sig) :
    sig.flavor = .sysv := by
  unfold ProofLib.Arm64.V4.callConvToCallSig? ProofLib.Arm64.V4.callConvToCallSigAux at hSig
  cases h1 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? cc.argLocs <;> rw [h1] at hSig
  · cases hSig
  · cases h2 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? cc.retLocs <;> rw [h2] at hSig
    · cases hSig
    · cases hSig; rfl

private theorem abiCallOk_weaken {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {a b : AbiSpec}
    (hStack : a.stackNeed ≤ b.stackNeed)
    (hPre : ∀ rb, b.pre rb ⊢ |==> a.pre rb)
    (hPost : ∀ rb rb', a.post rb rb' ⊢ b.post rb rb')
    (hOk : AbiCallOk onExit entry ctx a) :
    AbiCallOk onExit entry ctx b := by
  intro rb hsp hspAl hsn
  refine AtomSep.Reaches.bupd_left (Q := ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp _ ∗ a.pre rb) ?_
    (AtomSep.Reaches.mono_post ?_ (hOk rb hsp hspAl (Nat.le_trans hStack hsn)))
  · ipm enter as [hc, hr, hs, hp]
    ipm update hp' consuming hp by hPre rb
    ipm goal apply by AtomSep.bupd_intro _
    ipm frame!
  · intro pc'
    ipm enter as [pure hpc, hrest]
    ipm have exists rb', [pure hcs, hr, hs, hp] from hyp hrest
    ipm have hp' consuming hp by hPost rb rb'
    ipm goal split
    · exact hpc
    · ipm goal exists rb'; ipm frame!

private theorem fnSpecAt_v4Abi0 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {stackNeed : Nat}
    {sig : AtomSep.ABI.V2.CallSig} {abi : AbiSpec}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStack : abi.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.Arm64.V4.readCallConvArgs cc rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢
      abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
        (ProofLib.Arm64.V4.readCallConvArgs cc rb)) {})
    (hOk : AbiCallOk onExit entry ctx abi) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (v4Abi0 ccId cc abi)) := by
  have hFlav := callSig_flavor_sysv hSig
  refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk (by
    rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec]
    rw [hFlav]
    refine abiCallOk_weaken hStack
      (fun rb => by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Abi0]
        exact AtomSep.bupd_mono (hPre rb))
      (fun rb rb' => ?_) hOk
    dsimp only [v4Abi0, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvRets]
    ipm enter as hp
    ipm have hp' consuming hp by hPost rb rb'
    ipm frame!)

private theorem fnSpecAt_v4Abi1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {stackNeed : Nat}
    {sig : AtomSep.ABI.V2.CallSig} {abi : AbiSpec}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStack : abi.stackNeed ≤ stackNeed)
    (hRet : cc.retLocs = [.x 0])
    (hPre : ∀ rb, abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.Arm64.V4.readCallConvArgs cc rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢
      abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
        (ProofLib.Arm64.V4.readCallConvArgs cc rb)) { ({} : MachineRegs) with x0 := rb'.x0 })
    (hOk : AbiCallOk onExit entry ctx abi) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (v4Abi1 ccId cc abi)) := by
  have hFlav := callSig_flavor_sysv hSig
  refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk (by
    rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec]
    rw [hFlav]
    refine abiCallOk_weaken hStack
      (fun rb => by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Abi1]
        exact AtomSep.bupd_mono (hPre rb))
      (fun rb rb' => ?_) hOk
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Abi1, ProofLib.Arm64.V4.readCallConvRets]
    rw [hRet]
    dsimp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
    exact hPost rb rb')

private abbrev ekCc1 := ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false
private abbrev ekCc2 := ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false
private abbrev ekCc3 := ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 true
private abbrev ekCc4 := ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false
private abbrev ekCc5 := ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false
private abbrev ekCc6 := ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false
private abbrev ekCc7 := ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 true
private abbrev ekCc8 := ProofLib.Arm64.V4.aapcs64CallConv 8 1 0 0 false
private abbrev ekCc9 := ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false
private abbrev ekCc10 := ProofLib.Arm64.V4.aapcs64CallConv 7 0 0 0 true
private abbrev ekCc11 := ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false
private abbrev ekCc12 := ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false
private abbrev ekCc14 := ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false

private def ekPanicEnvCtx {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (abortPre : SepProp) : Arm64EnvCtx where
  symAddr := fun sym =>
    match GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.syms.find?
        (fun d => d.sym == sym) with
    | some s => pl.resolveTarget s.target s.addend
    | none => 0#64
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ dq srcBs, spec = v4Abi1 1 ekCc1 (memcpyUninitSpec dq srcBs)) ∨
    (sym = 1 ∧ ccId = 2 ∧ ∃ selfPtr chunkPtr dqChunk dec dec' chunk pa sa,
      spec = v4Abi0 2 ekCc2 (polyDecoderAddChunkCallSpec m.Heap m.Block
        selfPtr chunkPtr dqChunk dec dec' chunk pa sa
        deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN)) ∨
    (sym = 2 ∧ ccId = 3 ∧ ∃ selfPtr sretPtr dqDec dec optMsg pa sa,
      spec = v4Abi0 3 ekCc3 (polyDecoderDecodedMsgCallSpec m.Heap m.Block
        selfPtr sretPtr dqDec dec optMsg pa sa
        (deps.decodedMsgPhysNeed dec.ptsNeeded) (deps.decodedMsgSlotsNeed dec.ptsNeeded)
        deps.decodedMsgSN)) ∨
    (sym = 4 ∧ ccId = 5 ∧ spec = v4Abi0 5 ekCc5 rustNoAllocShimSpec) ∨
    (sym = 5 ∧ ccId = 6 ∧ ∃ pa sa, spec = v4Abi1 6 ekCc6 (rdlAllocSpec m.Heap m.Block pa sa deps.allocSN)) ∨
    (sym = 6 ∧ ccId = 7 ∧ ∃ dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec,
      spec = v4Abi0 7 ekCc7 (mlKemDecapsCallSpec K deps.decapsSN
        dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)) ∨
    (sym = 8 ∧ ccId = 1 ∧
      ((∃ sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa,
        spec = v4Abi1 1 ekCc1 (sliceConcat2CallSpec m.Heap m.Block
          sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa deps.concat2SN)) ∨
       (∃ sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa,
        spec = v4Abi1 1 ekCc1 (sliceConcat3CallSpec m.Heap m.Block
          sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa deps.concat3SN)))) ∨
    (sym = 9 ∧ ccId = 6 ∧ ∃ pa sa,
      spec = v4Abi1 6 ekCc6 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa deps.allocZeroedSN)) ∨
    (sym = 11 ∧ ccId = 8 ∧ ∃ pa sa saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen,
      spec = v4Abi1 8 ekCc8 (hkdfToSliceCallSpec F (m.Heap pa sa) deps.hkdfSN
        saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen)) ∨
    (sym = 12 ∧ ccId = 9 ∧ ∃ selfPtr kPtr dqK auth ep k pa sa, k.length ≤ 32 ∧
      spec = v4Abi0 9 ekCc9 (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        (deps.authUpdatePhysNeed auth) (deps.authUpdateSlotsNeed auth) deps.authUpdateSN)) ∨
    (sym = 14 ∧ ccId = 10 ∧ ∃ sretPtr keyPtr dataPtr dqKey dqData key data pa sa,
      spec = v4Abi0 10 ekCc10 (libcruxHmacSha256CallSpec F m.Heap m.Block
        sretPtr keyPtr dataPtr dqKey dqData key data pa sa
        deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN)) ∨
    (sym = 15 ∧ ccId = 11 ∧ ∃ ptr req pa sa,
      spec = v4Abi0 11 ekCc11 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN)) ∨
    (sym = 16 ∧ ccId = 12 ∧ spec = v4Abi1 12 ekCc12 isNonZeroCallSpec) ∨
    (sym = 26 ∧ ccId = 14 ∧ ∃ selfPtr oldPtr elemAlign elemSize oldCap bs pa sa,
      spec = v4Abi0 14 ekCc14 (doReserveGrowSpec m.Heap m.Block
        selfPtr oldPtr elemAlign elemSize oldCap bs pa sa deps.reallocSN)) ∨
    (sym = 31 ∧ ccId = 4 ∧
      spec = v4Abi0 4 ekCc4 (panicConstAtSpec PANIC_HOOK_STACK
        (pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id) abortPre))
  callsInd := fun _ _ _ => False
  callConvs := GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable

private abbrev ekCalleeStack {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (d : ProofLib.Arm64.V4.Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 1 => deps.addChunkSN
  | 2 => deps.decodedMsgSN
  | 5 => deps.allocSN
  | 6 => deps.decapsSN
  | 8 => Nat.max deps.concat2SN deps.concat3SN
  | 9 => deps.allocZeroedSN
  | 11 => deps.hkdfSN
  | 12 => deps.authUpdateSN
  | 14 => deps.hmacSN
  | 15 => deps.deallocSN
  | 16 => 16
  | 26 => 112 + deps.reallocSN
  | 31 => PANIC_HOOK_STACK
  | _ => 0

private abbrev ekMaxCalleeStack {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max PANIC_HOOK_STACK
    (Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps))))

private theorem writeMachineRegsList_cons (r : MachineRegs) (l : ProofLib.Arm64.V4.Arm64Loc) (v : Val)
    (rest : List (ProofLib.Arm64.V4.Arm64Loc × Val)) :
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList r ((l, v) :: rest) =
      ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList (ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs r l v) rest := rfl

private theorem ekCc1_write (a b c : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc1.argLocs [a, b, c] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64, x2 := c.as64 } := by
  have hl : ekCc1.argLocs = [.x 0, .x 1, .x 2] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc2_write (a b : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc2.argLocs [a, b] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64 } := by
  have hl : ekCc2.argLocs = [.x 0, .x 1] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc3_write (a b : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc3.argLocs [a, b] =
      { ({} : MachineRegs) with x0 := a.as64, x8 := b.as64 } := by
  have hl : ekCc3.argLocs = [.x 0, .x 8] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc4_write (a b : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc4.argLocs [a, b] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64 } := by
  have hl : ekCc4.argLocs = [.x 0, .x 1] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc5_write :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc5.argLocs [] = ({} : MachineRegs) := rfl

private theorem ekCc6_write (a b : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc6.argLocs [a, b] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64 } := by
  have hl : ekCc6.argLocs = [.x 0, .x 1] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc7_write (a b c d : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc7.argLocs [a, b, c, d] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64, x2 := c.as64, x8 := d.as64 } := by
  have hl : ekCc7.argLocs = [.x 0, .x 1, .x 2, .x 8] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc8_write (a0 a1 a2 a3 a4 a5 a6 a7 : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc8.argLocs [a0, a1, a2, a3, a4, a5, a6, a7] =
      { ({} : MachineRegs) with x0 := a0.as64, x1 := a1.as64, x2 := a2.as64, x3 := a3.as64, x4 := a4.as64, x5 := a5.as64, x6 := a6.as64, x7 := a7.as64 } := by
  have hl : ekCc8.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc9_write (a0 a1 a2 a3 : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc9.argLocs [a0, a1, a2, a3] =
      { ({} : MachineRegs) with x0 := a0.as64, x1 := a1.as64, x2 := a2.as64, x3 := a3.as64 } := by
  have hl : ekCc9.argLocs = [.x 0, .x 1, .x 2, .x 3] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc10_write (a0 a1 a2 a3 a4 a5 a6 a7 : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc10.argLocs [a0, a1, a2, a3, a4, a5, a6, a7] =
      { ({} : MachineRegs) with x0 := a0.as64, x1 := a1.as64, x2 := a2.as64, x3 := a3.as64, x4 := a4.as64, x5 := a5.as64, x6 := a6.as64, x8 := a7.as64 } := by
  have hl : ekCc10.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 8] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc11_write (a b c : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc11.argLocs [a, b, c] =
      { ({} : MachineRegs) with x0 := a.as64, x1 := b.as64, x2 := c.as64 } := by
  have hl : ekCc11.argLocs = [.x 0, .x 1, .x 2] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc12_write (a : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc12.argLocs [a] =
      { ({} : MachineRegs) with x0 := a.as64 } := by
  have hl : ekCc12.argLocs = [.x 0] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc14_write (a0 a1 a2 a3 a4 : Val) :
    ProofLib.Arm64.V4.writeCallConvLocs {} ekCc14.argLocs [a0, a1, a2, a3, a4] =
      { ({} : MachineRegs) with x0 := a0.as64, x1 := a1.as64, x2 := a2.as64, x3 := a3.as64, x4 := a4.as64 } := by
  have hl : ekCc14.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4] := rfl
  dsimp only [ProofLib.Arm64.V4.writeCallConvLocs]; rw [hl]
  simp only [List.zip, ProofLib.Arm64.V4.Arm64Loc.writeMachineRegsList,
    ProofLib.Arm64.V4.Arm64Loc.writeMachineRegs]; rfl

private theorem ekCc8_x (rb : MachineRegs) :
    let r := ProofLib.Arm64.V4.writeCallConvLocs {} ekCc8.argLocs (readCallConvArgs ekCc8 rb)
    r.x0 = rb.x0 ∧ r.x1 = rb.x1 ∧ r.x2 = rb.x2 ∧ r.x3 = rb.x3 ∧
    r.x4 = rb.x4 ∧ r.x5 = rb.x5 ∧ r.x6 = rb.x6 ∧ r.x7 = rb.x7 := by
  have hargs : readCallConvArgs ekCc8 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
       .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 rb.x6, .int .w64 rb.x7] := by
    have hl : ekCc8.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7] := rfl
    dsimp only [readCallConvArgs]; rw [hl]; rfl
  dsimp only; rw [hargs, ekCc8_write]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ekCc10_x (rb : MachineRegs) :
    let r := ProofLib.Arm64.V4.writeCallConvLocs {} ekCc10.argLocs (readCallConvArgs ekCc10 rb)
    r.x0 = rb.x0 ∧ r.x1 = rb.x1 ∧ r.x2 = rb.x2 ∧ r.x3 = rb.x3 ∧
    r.x4 = rb.x4 ∧ r.x5 = rb.x5 ∧ r.x6 = rb.x6 ∧ r.x8 = rb.x8 := by
  have hargs : readCallConvArgs ekCc10 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
       .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 rb.x6, .int .w64 rb.x8] := by
    have hl : ekCc10.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 8] := rfl
    dsimp only [readCallConvArgs]; rw [hl]; rfl
  dsimp only; rw [hargs, ekCc10_write]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ekCc14_x (rb : MachineRegs) :
    let r := ProofLib.Arm64.V4.writeCallConvLocs {} ekCc14.argLocs (readCallConvArgs ekCc14 rb)
    r.x0 = rb.x0 ∧ r.x1 = rb.x1 ∧ r.x2 = rb.x2 ∧ r.x3 = rb.x3 ∧ r.x4 = rb.x4 := by
  have hargs : readCallConvArgs ekCc14 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := by
    have hl : ekCc14.argLocs = [.x 0, .x 1, .x 2, .x 3, .x 4] := rfl
    dsimp only [readCallConvArgs]; rw [hl]; rfl
  dsimp only; rw [hargs, ekCc14_write]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ek_panic_lower {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx (ekPanicEnvCtx deps abortPre)
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_cc
      (GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.frameSize + ekMaxCalleeStack deps)
      .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout
        GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.frameSize
        GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.chunks)
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2 := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    refine Entails.trans hctx ?_; dsimp only [SpqrRecvCodeCtx]; ipm enter; ipm goal assumption
  have hven : ctx ⊢ AtomVeneersLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    let offs : List Nat :=
      [0x50, 0x5c, 0x68, 0x94, 0xa8, 0xd8, 0xec, 0xfc, 0x110, 0x114, 0x120, 0x194,
       0x1dc, 0x1e0, 0x1ec, 0x238, 0x240, 0x24c, 0x280, 0x294, 0x31c, 0x344, 0x358,
       0x394, 0x3a0, 0x3b0, 0x4c4, 0x4dc, 0x4f8, 0x50c, 0x51c, 0x534, 0x548, 0x55c,
       0x570, 0x584, 0x594, 0x5d4, 0x5dc, 0x60c, 0x618, 0x65c, 0x670, 0x680, 0x698,
       0x6ac, 0x6c0, 0x6d0, 0x838, 0x84c, 0x870, 0x888, 0x8a4, 0x8c8, 0x8d8, 0x8e4]
    have hmem : ekSentCt1RecvRecvCt2ChunkAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true := by
      decide
    have hemp : AtomSep.emp ⊢ AtomVeneersLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
      atomVeneersLoaded_of_relocs fun r hr hk => by
        have h1 := List.all_eq_true.mp hmem r hr
        rcases hk with hk | hk
        · simp only [hk, beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
          exact hpl.ven_ek_sent_ct1 r.offset h1
        · simp only [hk, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
          exact hpl.ven_ek_sent_ct1 r.offset h1
    ipm enter as _; ipm goal apply by hemp; ipm frame!
  have hloc145 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.2.2.2
  have hpanicAdd := panicConstAddAt_of_loc' hloc145 (Nat.le_refl _) hp
  refine spqrRecvCt2Chunk_lowerSoundWith onExit pl ctx
    (ekPanicEnvCtx deps abortPre) (ekMaxCalleeStack deps) (ekCalleeStack deps)
    hcode hven
    (by
      intro d _
      dsimp only [ekCalleeStack, ekMaxCalleeStack, ekSentCt1MidSN]
      split <;>
        repeat (first
          | exact Nat.zero_le _
          | exact Nat.le_max_left _ _
          | refine Nat.max_le.mpr ⟨?_, ?_⟩
          | refine Nat.le_trans ?_ (Nat.le_max_right _ _)))
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      dsimp only [ekPanicEnvCtx] at hCall
      have hfind : ∀ (s : Nat) (d0 : Arm64AtomCalleeDesc),
          GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.callees.filter
            (fun d => d.sym == s) = [d0] →
          desc.sym = s → desc = d0 := by
        intro s d0 hf hs
        have hm : desc ∈ [d0] := hf ▸ List.mem_filter.mpr ⟨hMem, beq_iff_eq.mpr hs⟩
        exact List.mem_singleton.mp hm
      rcases hCall with
        ⟨hs, _, dq, srcBs, rfl⟩ |
        ⟨hs, _, selfPtr, chunkPtr, dqChunk, dec, dec', chunk, pa, sa, rfl⟩ |
        ⟨hs, _, selfPtr, sretPtr, dqDec, dec, optMsg, pa, sa, rfl⟩ |
        ⟨hs, _, rfl⟩ |
        ⟨hs, _, pa, sa, rfl⟩ |
        ⟨hs, _, dkPtr, ct1Ptr, ct2Ptr, sretPtr, dqDk, dqCt1, dqCt2, dkVec, ct1Vec, ct2Vec, rfl⟩ |
        ⟨hs, _, hcat⟩ |
        ⟨hs, _, pa, sa, rfl⟩ |
        ⟨hs, _, pa, sa, saltPtr, ikmPtr, infoPtr, okmPtr, dqS, dqI, dqN, salt, ikm, info, okmLen, rfl⟩ |
        ⟨hs, _, selfPtr, kPtr, dqK, auth, ep, k, pa, sa, hk32, rfl⟩ |
        ⟨hs, _, sretPtr, keyPtr, dataPtr, dqKey, dqData, key, data, pa, sa, rfl⟩ |
        ⟨hs, _, ptr, req, pa, sa, rfl⟩ |
        ⟨hs, _, rfl⟩ |
        ⟨hs, _, selfPtr, oldPtr, elemAlign, elemSize, oldCap, bs, pa, sa, rfl⟩ |
        ⟨hs, _, rfl⟩
      · have hd := hfind 0 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc1 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 1 = some ekCc1 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi1 hSig (by dsimp [memcpyUninitSpec]; omega) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.memcpy_ok dq srcBs)
      · have hd := hfind 1 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc2 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 2 = some ekCc2 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (deps.poly_add_chunk_ok selfPtr chunkPtr dqChunk dec dec' chunk pa sa)
      · have hd := hfind 2 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc3 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 3 = some ekCc3 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (deps.poly_decoded_msg_ok selfPtr sretPtr dqDec dec optMsg pa sa)
      · have hd := hfind 4 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc5 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 5 = some ekCc5 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.shim_ok
      · have hd := hfind 5 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc6 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 6 = some ekCc6 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi1 hSig (Nat.le_refl _) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.alloc_ok pa sa)
      · have hd := hfind 6 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc7 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 7 = some ekCc7 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (deps.decaps_ok dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)
      · have hd := hfind 8 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc1 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 1 = some ekCc1 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
        rcases hcat with ⟨sret, slicesPtr, p0, p1, dqArr, dq0, dq1, s0, s1, pa, sa, rfl⟩ |
          ⟨sret, slicesPtr, p0, p1, p2, dqArr, dq0, dq1, dq2, s0, s1, s2, pa, sa, rfl⟩
        · exact fnSpecAt_v4Abi1 hSig (Nat.le_max_left _ _) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (deps.slice_concat2_ok sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa)
        · exact fnSpecAt_v4Abi1 hSig (Nat.le_max_right _ _) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (deps.slice_concat3_ok sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa)
      · have hd := hfind 9 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc6 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 6 = some ekCc6 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi1 hSig (Nat.le_refl _) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.alloc_zeroed_ok pa sa)
      · have hd := hfind 11 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc8 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 8 = some ekCc8 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
        exact fnSpecAt_v4Abi1 hSig (Nat.le_refl _) rfl
          (fun rb => by
            obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ekCc8_x rb
            dsimp only [hkdfToSliceCallSpec]; rw [h0, h1, h2, h3, h4, h5, h6, h7]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.hkdf_to_slice_ok pa sa saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen)
      · have hd := hfind 12 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc9 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 9 = some ekCc9 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (deps.auth_update_ok selfPtr kPtr dqK auth ep k pa sa hk32)
      · have hd := hfind 14 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc10 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 10 = some ekCc10 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _)
          (fun rb => by
            obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩ := ekCc10_x rb
            dsimp only [libcruxHmacSha256CallSpec]; rw [h0, h1, h2, h3, h4, h5, h6, h8]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.hmac_ok sretPtr keyPtr dataPtr dqKey dqData key data pa sa)
      · have hd := hfind 15 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc11 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 11 = some ekCc11 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (deps.dealloc_no_refund_ok ptr req pa sa)
      · have hd := hfind 16 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc12 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 12 = some ekCc12 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq
        change ProofLib.Arm64.V4.callConvToCallSig? ekCc12 16 .sysv = some sig at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
        exact fnSpecAt_v4Abi1 hSig (by dsimp [isNonZeroCallSpec]; omega) rfl (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.is_non_zero_ok
      · have hd := hfind 26 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc14 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 14 = some ekCc14 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq
        change ProofLib.Arm64.V4.callConvToCallSig? ekCc14 (112 + deps.reallocSN) .sysv = some sig at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _)
          (fun rb => by
            obtain ⟨h0, h1, h2, h3, h4⟩ := ekCc14_x rb
            dsimp only [doReserveGrowSpec]; rw [h0, h1, h2, h3, h4]; exact Entails.rfl)
          (fun rb _ => by
            obtain ⟨_, h1, h2, _, _⟩ := ekCc14_x rb
            dsimp only [doReserveGrowSpec]; rw [h1, h2]; exact Entails.rfl)
          (deps.do_reserve_grow_ok hpl hctx selfPtr oldPtr elemAlign elemSize oldCap bs pa sa)
      · have hd := hfind 31 _ rfl hs; subst hd
        have hcc_eq : calleeCc = ekCc4 := by
          have hl : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_ccTable.lookup 4 = some ekCc4 := rfl
          rw [hl] at hCc; exact (Option.some.inj hCc).symm
        subst hcc_eq; dsimp only [ekCalleeStack] at hSig
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact fnSpecAt_v4Abi0 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hpanicAdd)
    (hSyms := by
      have hall : GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.syms.all (fun s =>
          GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_hints.syms.find?
            (fun d => d.sym == s.sym) == some s) = true := by decide
      intro sym hMem
      have h1 := List.all_eq_true.mp hall sym hMem
      simp only [beq_iff_eq] at h1
      dsimp only [ekPanicEnvCtx]
      rw [h1])

private theorem frameChunks_ab0_mod16 {frameSize : Nat} {chunks : List ProofLib.Arm64.V4.FrameChunk}
    {ab : AllocaId → BitVec 64}
    (hLayout : ProofLib.Arm64.V4.FrameChunksAbLayout frameSize chunks ab)
    (hOff : ProofLib.Arm64.V4.frameChunkAllocaOff frameSize chunks 0 = -(frameSize : Int))
    (hMod16 : frameSize % 16 = 0) (hLt64 : frameSize < 2 ^ 64) :
    (ab 0).toNat % 16 = 0 := by
  rcases hLayout with ⟨sp0, hsp16, rfl⟩
  dsimp only [ProofLib.Arm64.V4.frameChunksAb]
  have hAux : (ProofLib.Arm64.V4.frameChunkAllocaOffAux (-(frameSize : Int)) 0 chunks).getD
      (-(frameSize : Int)) = -(frameSize : Int) := hOff
  rw [hAux, ProofLib.V4.L1.intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]
  have hfs : (BitVec.ofNat 64 frameSize).toNat = frameSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
  bv_omega

private theorem abiCallOk_ctx_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with pre := fun rb => ctx ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb hsp hspAl hsn
  refine AtomSep.Reaches.mono_pre ?_ (h rb hsp hspAl hsn)
  dsimp only
  ipm enter as [pers hc, hr, hs, hp]; ipm frame!

private theorem uninit_split_at (base : BitVec 64) {a b n m1 m2 : Nat}
    (hsum : m1 + m2 = n) (hab : a + m1 = b) (hle : n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) n ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) m1 ∗ ptsToUninit (base + BitVec.ofNat 64 b) m2 := by
  rw [← hsum, ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, hab]
  exact Entails.rfl

private theorem wpOps_v4Abi1_bupd_call {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi1 ccId cc abi))
    (hPre : P ⊢ (|==> abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars))) ∗ F)
    (hCont : ∀ rv : BitVec 64,
      abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
        (ProofLib.V4.envGetList env argVars)) { ({} : MachineRegs) with x0 := rv } ∗ F ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := v4Abi1 ccId cc abi) hCall hPre (fun rets => ?_)
  rcases rets with _ | ⟨rv, _ | ⟨_, _⟩⟩
  · dsimp only [v4Abi1]; ipm enter as [pure hF, _]; exact False.elim hF
  · cases rv <;> try (dsimp only [v4Abi1]; ipm enter as [pure hF, _]; exact False.elim hF)
    rename_i wrv rvVal; cases wrv <;> try (dsimp only [v4Abi1]; ipm enter as [pure hF, _]; exact False.elim hF)
    exact hCont rvVal
  · cases rv <;> try (dsimp only [v4Abi1]; ipm enter as [pure hF, _]; exact False.elim hF)
    rename_i wrv _; cases wrv <;> (dsimp only [v4Abi1]; ipm enter as [pure hF, _]; exact False.elim hF)

private theorem wpOps_v4Abi0_panic {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi0 ccId cc abi))
    (hPost : ∀ rb rb', abi.post rb rb' = ⌜False⌝)
    (hPre : P ⊢ abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) ∗ F) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := v4Abi0 ccId cc abi) hCall
    (Entails.trans hPre (AtomSep.sepConj_mono (AtomSep.bupd_intro _) Entails.rfl))
    (fun _ => by
      dsimp only [v4Abi0]; rw [hPost]; ipm enter as [[_, pure hF], _]; exact False.elim hF)

private theorem wpOps_v4Abi0_bupd_wand {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi0 ccId cc abi))
    (hRet0 : cc.retLocs = [] := by rfl) :
    (|==> abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars))) ∗
    (abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) {} -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := v4Abi0 ccId cc abi) hCall Entails.rfl (fun rets => by
    dsimp only [v4Abi0]
    ipm enter as [[pure hlen, hpost], hcont]
    rw [hRet0] at hlen
    have hrnil : rets = [] := List.eq_nil_of_length_eq_zero hlen
    subst hrnil
    dsimp only [List.reverse_nil, List.nil_append]
    ipm goal apply hyp hcont
    ipm goal assumption)

private theorem wpOps_v4Abi0_wand {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi0 ccId cc abi))
    (hRet0 : cc.retLocs = [] := by rfl) :
    abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) ∗
    (abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) {} -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro _) Entails.rfl)
    (wpOps_v4Abi0_bupd_wand hCall hRet0)

private theorem wpOps_v4Abi1_bupd_wand {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi1 ccId cc abi)) :
    (|==> abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars))) ∗
    (∀ₛ rv : BitVec 64,
      abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
        (ProofLib.V4.envGetList env argVars)) { ({} : MachineRegs) with x0 := rv } -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  wpOps_v4Abi1_bupd_call hCall Entails.rfl (fun rv => by
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepForall_elim _ rv)) ?_
    ipm enter as [hpost, hcont]
    ipm goal apply hyp hcont
    ipm goal assumption)

private theorem wpOps_v4Abi1_wand {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi1 ccId cc abi)) :
    abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) ∗
    (∀ₛ rv : BitVec 64,
      abi.post (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
        (ProofLib.V4.envGetList env argVars)) { ({} : MachineRegs) with x0 := rv } -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro _) Entails.rfl)
    (wpOps_v4Abi1_bupd_wand hCall)

private theorem wpOps_v4Abi0_panic_wand {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {abi : AbiSpec}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    (hCall : envCtx.calls sym ccId (v4Abi0 ccId cc abi))
    (hPost : ∀ rb rb', abi.post rb rb' = ⌜False⌝) :
    abi.pre (ProofLib.Arm64.V4.writeCallConvLocs {} cc.argLocs
      (ProofLib.V4.envGetList env argVars)) ∗
    (∃ₛ P : SepProp, P) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k :=
  wpOps_v4Abi0_panic hCall hPost Entails.rfl

private theorem ek_panic_rodata_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢
      ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
        (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
        (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
  have hscka : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl := by
    refine Entails.trans hctx ?_; dsimp only [SpqrRecvCodeCtx]; ipm enter; ipm goal assumption
  have hzero : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl := by
    refine Entails.trans hctx ?_; dsimp only [SpqrRecvCodeCtx]; ipm enter; ipm goal assumption
  have hct : ctx ⊢ RODataAtomLoaded ctLabelAtom pl := by
    refine Entails.trans hctx ?_; dsimp only [SpqrRecvCodeCtx]; ipm enter; ipm goal assumption
  have h1 := Entails.trans hscka (roDataAtomLoaded_ptsTo_bounds (atom := sckaLabelAtom) (pl := pl))
  have h2 := Entails.trans hzero (roDataAtomLoaded_ptsTo_bounds (atom := zeroSalt32Atom) (pl := pl))
  have h3 := Entails.trans hct (roDataAtomLoaded_ptsTo_bounds (atom := ctLabelAtom) (pl := pl))
  rw [sckaLabelAtom_bytes] at h1
  rw [zeroSalt32Atom_bytes] at h2
  rw [ctLabelAtom_bytes] at h3
  ipm enter as pers hc
  ipm have [pure b1, p1] consuming hc by h1
  ipm have [pure b2, p2] consuming hc by h2
  ipm have [pure b3, p3] consuming hc by h3
  ipm frame!
  have hs1 : sckaLabelAtom.size = 33 := rfl
  have hs2 : zeroSalt32Atom.size = 32 := rfl
  have hs3 : ctLabelAtom.size = 35 := rfl
  exact ⟨by omega, by omega, by omega⟩

private theorem leBytes128_word128OfBytesLE_16 {s : List (BitVec 8)} (h : s.length = 16) :
    leBytes128 (word128OfBytesLE s 0) = s := by
  have h128 := LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_128_eq
    (bs := s ++ List.replicate 112 0#8) (by simp [h])
  have htk := congrArg (List.take 16) h128
  have hlen16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128, leBytes64]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_append_of_le_length (by rw [hlen16]), List.take_of_length_le (by rw [hlen16])] at htk
  have hw : word128OfBytesLE (s ++ List.replicate 112 0#8) 0 = word128OfBytesLE s 0 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  rw [← hw]; exact htk.symm

private theorem ptsTo_32_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128, leBytes64]
  have h128 := LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_128_eq (bs := bs ++ List.replicate 96 0#8) (by simp [h])
  have htk := congrArg (List.take 32) h128
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at htk
  have htake2 : ∀ (a b d : List (BitVec 8)), a.length = 16 → b.length = 16 →
      List.take 32 (a ++ (b ++ d)) = a ++ b := by
    intro a b d ha hb
    rw [List.take_append, ha, List.take_of_length_le (by omega),
      show (32 - 16 : Nat) = 16 by rfl, List.take_append, hb, List.take_of_length_le (by omega),
      show (16 - 16 : Nat) = 0 by rfl, List.take_zero, List.append_nil]
  rw [htake2 _ _ _ (h16 _) (h16 _)] at htk
  have hw0 : word128OfBytesLE (bs ++ List.replicate 96 0#8) 0 = word128OfBytesLE bs 0 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  have hw16 : word128OfBytesLE (bs ++ List.replicate 96 0#8) 16 = word128OfBytesLE bs 16 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  rw [hw0, hw16] at htk
  conv_lhs => rw [htk]
  rw [ptsTo_append (by simp [h16]), h16]

private theorem ptsTo_48_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128, leBytes64]
  have h128 := LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_128_eq (bs := bs ++ List.replicate 80 0#8) (by simp [h])
  have htk := congrArg (List.take 48) h128
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at htk
  have htake3 : ∀ (a b c d : List (BitVec 8)), a.length = 16 → b.length = 16 → c.length = 16 →
      List.take 48 (a ++ (b ++ (c ++ d))) = a ++ (b ++ c) := by
    intro a b c d ha hb hc
    rw [List.take_append, ha, List.take_of_length_le (by omega),
      show (48 - 16 : Nat) = 32 by rfl, List.take_append, hb, List.take_of_length_le (by omega),
      show (32 - 16 : Nat) = 16 by rfl, List.take_append, hc, List.take_of_length_le (by omega),
      show (16 - 16 : Nat) = 0 by rfl, List.take_zero, List.append_nil]
  rw [htake3 _ _ _ _ (h16 _) (h16 _) (h16 _)] at htk
  have hw0 : word128OfBytesLE (bs ++ List.replicate 80 0#8) 0 = word128OfBytesLE bs 0 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  have hw16 : word128OfBytesLE (bs ++ List.replicate 80 0#8) 16 = word128OfBytesLE bs 16 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  have hw32 : word128OfBytesLE (bs ++ List.replicate 80 0#8) 32 = word128OfBytesLE bs 32 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD]
    repeat (rw [List.getElem?_append_left (by omega)])
  rw [hw0, hw16, hw32] at htk
  conv_lhs => rw [htk]
  repeat rw [ptsTo_append (by simp [h16]), h16]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_128_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE bs 112))) := by
  have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128, leBytes64]
  conv_lhs => rw [LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_128_eq h]
  repeat rw [ptsTo_append (by simp [h16]), h16]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsToUninit_128_split (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16) := by
  rw [show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) by rfl]
  repeat rw [ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc]; rfl

private theorem ek_panic_b18_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (a0 decBuf macBuf ct2Buf ss0Buf ssBuf cmBuf : BitVec 64)
    (cmCap pa11 sa11 : Nat) (ep : Epoch)
    (ctMacData macBytes computedMac : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (R : SepProp)
    (hcm_le : ctMacData.length ≤ cmCap) (hcm_63 : cmCap < 2 ^ 63) (hcm_ne : cmBuf ≠ 0#64)
    (hep_max : ep = BitVec.allOnes 64)
    (hmac_len : macBytes.length = 32) (hcomp_len : computedMac.length = 32)
    (hcmp_false : (compare_prefix macBytes computedMac != 0#8) = false) :
    ptsTo (ab 0 + 8#64) .full (leBytes64 160#64) ∗
    ptsTo (ab 0 + 48#64) .full (leBytes64 macBuf) ∗
    ptsTo (ab 0 + 64#64) .full (leBytes64 ep) ∗
    SpqrByteVecOwn m.Block (ab 0 + 1248#64) .full computedMac ∗
    ptsTo cmBuf .full ctMacData ∗
    ptsToUninit (cmBuf + BitVec.ofNat 64 ctMacData.length) (cmCap - ctMacData.length) ∗
    m.Block cmBuf cmCap ∗
    ptsTo macBuf .full macBytes ∗
    m.Heap pa11 sa11 ∗ abortPre ∗ R ⊢
    wpBlockTerm arm64V4Arch ProofLib.V4.LeakModel.erased (ekPanicEnvCtx deps abortPre) {}
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2 ab
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 18
      [.int .w64 (BitVec.ofNat 64 cmCap), .int .w64 ss0Buf, .int .w64 (ab 0 + 2400#64),
       .int .w64 a0, .int .w64 decBuf, .int .w64 ep, .int .w64 32#64, .int .w64 ct2Buf,
       .int .w64 ssBuf, .int .w64 cmBuf] := by
  ipm enter as [h8, h48, h64, hcompVec, hcmPts, hcmUninit, hcmBlk, hMacPts, hheap11, habort, hR]
  -- B18: dealloc(cmBuf, cmCap, 1) -> B19
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm goal apply by wpOps_v4Abi0_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, cmBuf, cmCap, pa11, sa11, rfl⟩))))))))))))
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ekCc11_write]
  dsimp only [ProofLib.V4.Val.as64, freeBlockNoRefundSpec]
  ipm goal split left [hcmPts, hcmUninit, hcmBlk, hheap11]
  · ipm update hcmU0 consuming hcmPts by
      AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := ctMacData) (len := ctMacData.length) Entails.rfl rfl rfl
    have hcmU_join : ptsToUninit cmBuf ctMacData.length ∗
        ptsToUninit (cmBuf + BitVec.ofNat 64 ctMacData.length) (cmCap - ctMacData.length) ⊢
        ptsToUninit cmBuf cmCap := by
      have h1 : cmCap = ctMacData.length + (cmCap - ctMacData.length) := by omega
      conv_rhs => rw [h1, ptsToUninit_add (by omega)]
      exact Entails.rfl
    ipm have hcmU consuming [hcmU0, hcmUninit] by hcmU_join
    ipm goal apply by AtomSep.bupd_intro _
    ipm frame [hcmU, hcmBlk, hheap11]
    ipm goal pure
    exact ⟨rfl, hcm_ne⟩
  · ipm intro hheap11
    v5_ipm_do prog_steps_block
    -- B19: unpack computedMac SpqrByteVecOwn at ab 0 + 1248, split mac & computedMac into 2x16B
    ipm have exists compCap, exists compBuf, [pure hcompMeta, hcompCapU64, hcompBufU64, hcompLenU64, hcompBufOwn] consuming hcompVec by
      spqrByteVecOwn_eq m.Block (ab 0 + 1248#64) .full computedMac
    rcases hcompMeta with ⟨_, hcomp_le, hcomp_63, hcomp_ne, hcompBuf_bnd⟩
    have hcompBufUnpack : (if compCap = 0 then AtomSep.emp else ptsTo compBuf .full computedMac ∗
        if Dfrac.full = Dfrac.full then
          ptsToUninit (compBuf + BitVec.ofNat 64 computedMac.length) (compCap - computedMac.length) ∗
            m.Block compBuf compCap
        else AtomSep.emp) ⊢
        ptsTo compBuf .full computedMac ∗
        ptsToUninit (compBuf + BitVec.ofNat 64 computedMac.length) (compCap - computedMac.length) ∗
        m.Block compBuf compCap := by
      rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
    ipm have [hcompPts, hcompUninit, hcompBlk] consuming hcompBufOwn by hcompBufUnpack
    have h1248_c : ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 compCap) ⊢
        ptsTo (ab 0 + 1248#64) .full (leBytes64 (BitVec.ofNat 64 compCap)) := Entails.rfl
    have h1256_c : ptsToU64 (ab 0 + 1248#64 + 8#64) .full compBuf ⊢
        ptsTo (ab 0 + 1256#64) .full (leBytes64 compBuf) := by
      rw [BitVec.add_assoc]; exact Entails.rfl
    have h1264_c : ptsToU64 (ab 0 + 1248#64 + 16#64) .full (BitVec.ofNat 64 computedMac.length) ⊢
        ptsTo (ab 0 + 1264#64) .full (leBytes64 32#64) := by
      rw [BitVec.add_assoc, hcomp_len]; exact Entails.rfl
    ipm have hcompCapU64 consuming hcompCapU64 by h1248_c
    ipm have hcompBufU64 consuming hcompBufU64 by h1256_c
    ipm have hcompLenU64 consuming hcompLenU64 by h1264_c
    ipm have [hmac_0, hmac_16] consuming hMacPts by ptsTo_32_split macBuf hmac_len
    ipm have [hcmp_0, hcmp_16] consuming hcompPts by ptsTo_32_split compBuf hcomp_len
    v5_ipm_do prog_steps_block
    repeat v5_ipm_do (prog_enter; prog_steps_block)
    have hdec32 : ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w64
        (List.take 8 (List.drop 0 (leBytes64 32#64))) = .int .w64 32#64 := by
      simp only [ProofLib.V4.Val.decodeLE, List.drop_zero, word64OfBytesLE, leBytes64]; decide
    have hdec160' : ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w64
        (List.take 8 (List.drop 0 (leBytes64 160#64))) = .int .w64 160#64 := by
      simp only [ProofLib.V4.Val.decodeLE, List.drop_zero, word64OfBytesLE, leBytes64]; decide
    rw [hdec32, hdec160']
    simp only [↓reduceDIte]
    rw [show ((32#64).ule (160#64 - 129#64)) = false from by decide, ite_eq_right (fun h => by cases h)]
    repeat v5_ipm_do (prog_enter; prog_steps_block)
    -- B37: since compare_prefix macBytes computedMac = 0#8 and both have length 32, macBytes = computedMac!
    have hmac_eq : macBytes = computedMac := by
      have hcp0 : compare_prefix macBytes computedMac = 0#8 := by
        simpa [bne_iff_ne] using hcmp_false
      have hiff : (if macBytes == computedMac then 0#8 else 1#8) = 0#8 ↔
          macBytes = computedMac.take macBytes.length := by
        rw [List.take_of_length_le (by omega)]
        by_cases h : macBytes = computedMac <;> simp [h]
      have his := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure.compare_prefix_of_zero_iff
        (b := if macBytes == computedMac then 0#8 else 1#8) (by omega) hiff
      rw [hcp0, LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure.isNonZero_eq_if] at his
      by_cases h : macBytes = computedMac
      · exact h
      · simp [h] at his
    rw [hmac_eq]
    simp only [BitVec.xor_self,
      show (0#128 ||| 0#128) = 0#128 from rfl,
      show ProofLib.Arm64.V4.evalSimdExtVal true 8#4 0#128 0#128 = 0#128 from by decide,
      show BitVec.truncate 64 0#128 = 0#64 from rfl,
      show BitVec.zeroExtend 128 0#64 = 0#128 from rfl,
      show (0#64 >>> 32) = 0#64 from rfl,
      show (0#64 >>> 16) = 0#64 from rfl,
      show (0#64 >>> 8) = 0#64 from rfl,
      show (0#64 ||| 0#64) = 0#64 from rfl,
      show BitVec.truncate 32 0#64 = 0#32 from rfl,
      show (0#32 ||| 0#32) = 0#32 from rfl,
      show BitVec.zeroExtend 64 0#32 = 0#64 from rfl]
    v5_ipm_do prog_enter
    -- B37 call 16: is_non_zero(0) -> 0
    ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, rfl⟩)))))))))))))
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ekCc12_write]
    dsimp only [ProofLib.V4.Val.as64, isNonZeroCallSpec]
    ipm goal split left []
    · ipm goal assumption
    · ipm intro pure isNzRet, pure hNzEq
      have hnz0 : isNzRet = 0#64 := by
        rw [hNzEq]; decide
      rw [hnz0]
      v5_ipm_do prog_steps_block
      have hcomp_ne_b : (BitVec.ofNat 64 compCap == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr ?_
        intro heq
        have h0' := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h0'; omega
      rw [hcomp_ne_b, ite_eq_right (fun h => by cases h)]
      -- B38: dealloc(compBuf, compCap, 1) -> B39
      v5_ipm_do (prog_enter; prog_steps_block)
      have hcomp_join : ptsTo compBuf .full (leBytes128 (word128OfBytesLE computedMac 0)) ∗
          ptsTo (compBuf + 16#64) .full (leBytes128 (word128OfBytesLE computedMac 16)) ⊢
          ptsTo compBuf .full computedMac := by
        rw [ptsTo_32_split compBuf hcomp_len]; exact Entails.rfl
      ipm have hcompPts consuming [hcmp_0, hcmp_16] by hcomp_join
      ipm goal apply by wpOps_v4Abi0_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, compBuf, compCap, pa11, sa11, rfl⟩))))))))))))
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [ekCc11_write]
      dsimp only [ProofLib.V4.Val.as64, freeBlockNoRefundSpec]
      ipm goal split left [hcompPts, hcompUninit, hcompBlk, hheap11]
      · ipm update hcompU0 consuming hcompPts by
          AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := computedMac) (len := computedMac.length) Entails.rfl rfl rfl
        have hcompU_join : ptsToUninit compBuf computedMac.length ∗
            ptsToUninit (compBuf + BitVec.ofNat 64 computedMac.length) (compCap - computedMac.length) ⊢
            ptsToUninit compBuf compCap := by
          have h1 : compCap = computedMac.length + (compCap - computedMac.length) := by omega
          conv_rhs => rw [h1, ptsToUninit_add (by omega)]
          exact Entails.rfl
        ipm have hcompU consuming [hcompU0, hcompUninit] by hcompU_join
        ipm goal apply by AtomSep.bupd_intro _
        ipm frame [hcompU, hcompBlk, hheap11]
        ipm goal pure
        exact ⟨rfl, hcomp_ne⟩
      · ipm intro hheap11
        v5_ipm_do prog_steps_block
        -- B39 -> B57 -> B78
        rw [hep_max]
        repeat v5_ipm_do (prog_enter; prog_steps_block)
        rw [show ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (BitVec.allOnes 64) 1#64 = true from by decide]
        simp only [↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        have hsym30 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 30 =
            pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id := by
          have h1 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 30 =
              pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id + 0#64 + 0#64 := rfl
          rw [h1, BitVec.add_zero, BitVec.add_zero]
        ipm goal apply by wpOps_v4Abi0_panic_wand (envCtx := ekPanicEnvCtx deps abortPre)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))))))
          (fun _ _ => rfl)
        dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [ekCc4_write]
        dsimp only [ProofLib.V4.Val.as64, panicConstAtSpec]
        ipm goal split left [habort]
        · ipm frame [habort]
          ipm goal pure
          exact hsym30
        · ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _

private theorem ek_panic_b17_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (a0 decBuf macBuf ct2Buf ct1Buf' ss0Buf ssBuf infoBuf : BitVec 64)
    (ct1Cap' infoCap pa9 sa9 : Nat)
    (ep : Epoch) (auth0 : Authenticator) (ct1 decoded : List (BitVec 8))
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (ab : AllocaId → BitVec 64) (R : SepProp)
    (hab_mod : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (_hmac_bnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (_hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (hct1_ge : 1088 ≤ ct1Cap') (hct1_63 : ct1Cap' < 2 ^ 63)
    (_hct1_ne : ct1Buf' ≠ 0#64) (hct1Buf_bnd : ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hroCtBnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hep_max : ep = BitVec.allOnes 64)
    (_hrk_len : auth0.rootKey.length = 32) (_hmk_len : auth0.macKey.length = 32)
    (hct1_len : ct1.length = 960) (hdec160 : decoded.length = 160)
    (hcmp_false :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := Authenticator.update F auth0 ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128))).take 32
      (compare_prefix (decoded.drop 128) computedMac != 0#8) = false)
    (hpa9 : optAllocPhysCost 1131 + deps.hmacPhysNeed ≤ pa9)
    (hsa9 : optAllocSlotsCost 1131 + deps.hmacSlotsNeed ≤ sa9) :
    let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
    let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
    let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
    let auth' := Authenticator.update F auth0 ep ss
    ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
    ptsTo (ab 0) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 8#64) .full (leBytes64 160#64) ∗
    ptsTo (ab 0 + 48#64) .full (leBytes64 macBuf) ∗
    ptsTo (ab 0 + 56#64) .full (leBytes64 ct1Buf') ∗
    ptsTo (ab 0 + 64#64) .full (leBytes64 ep) ∗
    ptsToUninit (ab 0 + 496#64) 672 ∗
    AuthenticatorOwn m.Block (ab 0 + 1168#64) .full auth' ∗
    ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap') ∗
    ptsToU64 (ab 0 + 1224#64) .full ct1Buf' ∗
    ptsTo (ab 0 + 1232#64) .full (leBytes64 960#64) ∗
    ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr sckaLabelAtom.id) ∗
    ptsToU64 (ab 0 + 1248#64 + 8#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) ∗
    ptsToU64 (ab 0 + 1248#64 + 16#64) .full (ab 0 + 2208#64) ∗
    ptsToU64 (ab 0 + 1248#64 + 24#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) ∗
    ptsToUninit (ab 0 + 1280#64) 928 ∗
    ptsTo (ab 0 + 2208#64) .full (u64ToBeBytes ep) ∗
    ptsToUninit (ab 0 + 2216#64) 120 ∗
    ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
    ptsToU64 (ab 0 + 2352#64) .full infoBuf ∗
    ptsToU64 (ab 0 + 2360#64) .full 41#64 ∗
    ptsTo ct1Buf' .full ct1 ∗
    ptsToUninit (ct1Buf' + BitVec.ofNat 64 ct1.length) (ct1Cap' - ct1.length) ∗
    m.Block ct1Buf' ct1Cap' ∗
    ptsTo ct2Buf .full (decoded.take 128) ∗
    ptsTo macBuf .full (decoded.drop 128) ∗
    m.Heap pa9 sa9 ∗ abortPre ∗ R ⊢
    wpBlockTerm arm64V4Arch ProofLib.V4.LeakModel.erased (ekPanicEnvCtx deps abortPre) {}
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2 ab
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 17
      [.int .w64 ss0Buf, .int .w64 (ab 0 + 2400#64), .int .w64 a0,
       .int .w64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 ep), .int .w64 decBuf,
       .int .w64 ep, .int .w64 32#64, .int .w64 ct2Buf, .int .w64 ssBuf, .int .w64 960#64] := by
  dsimp only
  ipm enter as [hroCt, h0, h8, h48, h56, h64, hu496_672, hauthStack', hct1CapS, hct1BufS, hct1LenS,
    h1248, h1256, h1264, h1272, hu1280_928, h2208_ep, hu2216_120,
    hinfoCapU64, hinfoBufU64, hinfoLenU64,
    hct1Pts, hct1Uninit, hct1Blk, hct2HeapPts, hMacPts, hheap9, habort, hR]
  -- B17: copy ct2 (128B) to ct1Buf' + 960, slice_concat3, libcrux_hmac_sha256
  let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
  let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
  let auth' := Authenticator.update F auth0 ep ss
  have hauth'_lens : auth'.rootKey.length = 32 ∧ auth'.macKey.length = 32 :=
    authUpdate_lengths F auth0 ep ss
  have hmk'_len : auth'.macKey.length = 32 := hauth'_lens.2
  have hauth_split : AuthenticatorOwn m.Block (ab 0 + 1168#64) .full auth' ⊢
      SpqrByteVecOwn m.Block (ab 0 + 1168#64) .full auth'.rootKey ∗
      SpqrByteVecOwn m.Block (ab 0 + 1192#64) .full auth'.macKey := by
    dsimp only [AuthenticatorOwn]
    rw [BitVec.add_assoc]
    exact AtomSep.sepConj_elim_right _ _
  ipm have [hrkOwn', hmkOwn'] consuming hauthStack' by hauth_split
  ipm have exists mkCap, exists mkBuf, [pure hmkMeta, hmkCapU64, hmkBufU64, hmkLenU64, hmkBufOwn] consuming hmkOwn' by
    spqrByteVecOwn_eq m.Block (ab 0 + 1192#64) .full auth'.macKey
  rcases hmkMeta with ⟨_, hmk_le, hmk_63, hmk_ne, hmkBuf_bnd⟩
  have hmkBufUnpack : (if mkCap = 0 then AtomSep.emp else ptsTo mkBuf .full auth'.macKey ∗
      if Dfrac.full = Dfrac.full then
        ptsToUninit (mkBuf + BitVec.ofNat 64 auth'.macKey.length) (mkCap - auth'.macKey.length) ∗
          m.Block mkBuf mkCap
      else AtomSep.emp) ⊢
      ptsTo mkBuf .full auth'.macKey ∗
      ptsToUninit (mkBuf + BitVec.ofNat 64 auth'.macKey.length) (mkCap - auth'.macKey.length) ∗
      m.Block mkBuf mkCap := by
    rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
  ipm have [hmkPts, hmkUninit, hmkBlk] consuming hmkBufOwn by hmkBufUnpack
  have h1200 : ptsToU64 (ab 0 + 1192#64 + 8#64) .full mkBuf ⊢ ptsToU64 (ab 0 + 1200#64) .full mkBuf := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have h1208 : ptsToU64 (ab 0 + 1192#64 + 16#64) .full (BitVec.ofNat 64 auth'.macKey.length) ⊢
      ptsToU64 (ab 0 + 1208#64) .full 32#64 := by
    rw [BitVec.add_assoc, hmk'_len]; exact Entails.rfl
  ipm have hmkBufU64 consuming hmkBufU64 by h1200
  ipm have hmkLenU64 consuming hmkLenU64 by h1208
  have hct2_len : (decoded.take 128).length = 128 := by rw [List.length_take]; omega
  ipm have [hc2_0, hc2_16, hc2_32, hc2_48, hc2_64, hc2_80, hc2_96, hc2_112] consuming hct2HeapPts by
    ptsTo_128_split ct2Buf hct2_len
  have hct1_u_split : ptsToUninit (ct1Buf' + BitVec.ofNat 64 ct1.length) (ct1Cap' - ct1.length) ⊢
      ptsToUninit (ct1Buf' + 960#64) 16 ∗ ptsToUninit (ct1Buf' + 976#64) 16 ∗
      ptsToUninit (ct1Buf' + 992#64) 16 ∗ ptsToUninit (ct1Buf' + 1008#64) 16 ∗
      ptsToUninit (ct1Buf' + 1024#64) 16 ∗ ptsToUninit (ct1Buf' + 1040#64) 16 ∗
      ptsToUninit (ct1Buf' + 1056#64) 16 ∗ ptsToUninit (ct1Buf' + 1072#64) 16 ∗
      ptsToUninit (ct1Buf' + 1088#64) (ct1Cap' - 1088) := by
    rw [hct1_len]
    have h1 : ct1Cap' - 960 = 128 + (ct1Cap' - 1088) := by omega
    rw [h1, ptsToUninit_add (by omega), ptsToUninit_128_split]
    simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; exact Entails.rfl
  ipm have [hcu_0, hcu_16, hcu_32, hcu_48, hcu_64, hcu_80, hcu_96, hcu_112, hct1_uRem] consuming hct1Uninit by hct1_u_split
  have h1256_n : ptsToU64 (ab 0 + 1248#64 + 8#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) ⊢
      ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have h1264_n : ptsToU64 (ab 0 + 1248#64 + 16#64) .full (ab 0 + 2208#64) ⊢
      ptsToU64 (ab 0 + 1264#64) .full (ab 0 + 2208#64) := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have h1272_n : ptsToU64 (ab 0 + 1248#64 + 24#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) ⊢
      ptsToU64 (ab 0 + 1272#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  ipm have h1256 consuming h1256 by h1256_n
  ipm have h1264 consuming h1264 by h1264_n
  ipm have h1272 consuming h1272 by h1272_n
  ipm have [hu1280_8, hu1288_920] consuming hu1280_928 by
    uninit_split_at (ab 0) (a := 1280) (b := 1288) (m1 := 8) (m2 := 920) rfl rfl (by omega)
  ipm have [hu1288_8, hu1296_912] consuming hu1288_920 by
    uninit_split_at (ab 0) (a := 1288) (b := 1296) (m1 := 8) (m2 := 912) rfl rfl (by omega)
  ipm have [hu496_80, hu576_592] consuming hu496_672 by
    uninit_split_at (ab 0) (a := 496) (b := 576) (m1 := 80) (m2 := 592) rfl rfl (by omega)
  ipm have [hu576_8, hu584_584] consuming hu576_592 by
    uninit_split_at (ab 0) (a := 576) (b := 584) (m1 := 8) (m2 := 584) rfl rfl (by omega)
  v5_ipm_do (prog_enter; prog_steps_block)
  -- B17 call 8: slice_concat3(sret = ab 0 + 2208, slicesPtr = ab 0 + 1248, 3)
  let ctMacData : List (BitVec 8) := Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128)
  have hctLab_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe_len : (toBEBytes 8 ep).length = 8 := by rw [hep_max]; decide
  have hct12_len : (ct1 ++ decoded.take 128).length = 1088 := by rw [List.length_append, hct1_len, hct2_len]
  have hctMacData_len : ctMacData.length = 1131 := by
    dsimp only [ctMacData]; rw [List.length_append, List.length_append, hctLab_len, hbe_len, hct12_len]
  have hsym13 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 13 = pl.atomAddr ctLabelAtom.id := by
    have h1 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 13 =
        pl.atomAddr ctLabelAtom.id + 0#64 + 0#64 := rfl
    rw [h1, BitVec.add_zero, BitVec.add_zero]
  have hct1_join : ptsTo ct1Buf' .full ct1 ∗
      ptsTo (ct1Buf' + 960#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 0)) ∗
      ptsTo (ct1Buf' + 976#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 16)) ∗
      ptsTo (ct1Buf' + 992#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (decoded.take 128) 32))) ∗
      ptsTo (ct1Buf' + 1008#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (decoded.take 128) 48))) ∗
      ptsTo (ct1Buf' + 1024#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 64)) ∗
      ptsTo (ct1Buf' + 1040#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 80)) ∗
      ptsTo (ct1Buf' + 1056#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 96)) ∗
      ptsTo (ct1Buf' + 1072#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 112)) ⊢
      ptsTo ct1Buf' .full (ct1 ++ decoded.take 128) := by
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
    rw [ptsTo_append (by rw [hct1_len, hct2_len]; omega), hct1_len, ptsTo_128_split (ct1Buf' + 960#64) hct2_len]
    simp only [BitVec.add_assoc, show (960#64 + 16#64 : BitVec 64) = 976#64 by rfl,
      show (960#64 + 32#64 : BitVec 64) = 992#64 by rfl, show (960#64 + 48#64 : BitVec 64) = 1008#64 by rfl,
      show (960#64 + 64#64 : BitVec 64) = 1024#64 by rfl, show (960#64 + 80#64 : BitVec 64) = 1040#64 by rfl,
      show (960#64 + 96#64 : BitVec 64) = 1056#64 by rfl, show (960#64 + 112#64 : BitVec 64) = 1072#64 by rfl]
    exact Entails.rfl
  ipm have hct1Full consuming [hct1Pts, H1111111111, H111111111, H1111111, H111111, H11111111111111,
      H1111111111111, H111111111111, H11111111111] by hct1_join
  have h576_be : ptsTo (ab 0 + 576#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 ep))) ⊢
      ptsTo (ab 0 + 576#64) .full (toBEBytes 8 ep) := by
    rw [show Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 ep)) =
        toBEBytes 8 ep by rw [hep_max]; decide]
    exact Entails.rfl
  ipm have h576_ep consuming H11111111 by h576_be
  have h1248_s : ptsTo (ab 0 + 1248#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 (arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 13))) ⊢
      ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr ctLabelAtom.id) := by
    rw [hsym13]; exact Entails.rfl
  have h1256_s : ptsTo (ab 0 + 1256#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 35#64)) ⊢
      ptsToU64 (ab 0 + 1248#64 + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) := by
    rw [BitVec.add_assoc, hctLab_len]; exact Entails.rfl
  have h1264_s : ptsTo (ab 0 + 1264#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 (ab 0 + 576#64))) ⊢
      ptsToU64 (ab 0 + 1248#64 + 16#64) .full (ab 0 + 576#64) := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have h1272_s : ptsTo (ab 0 + 1272#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 8#64)) ⊢
      ptsToU64 (ab 0 + 1248#64 + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length) := by
    rw [BitVec.add_assoc, hbe_len]; exact Entails.rfl
  have h1280_s : ptsTo (ab 0 + 1280#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 ct1Buf')) ⊢
      ptsToU64 (ab 0 + 1248#64 + 32#64) .full ct1Buf' := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have h1288_s : ptsTo (ab 0 + 1288#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 1088#64)) ⊢
      ptsToU64 (ab 0 + 1248#64 + 40#64) .full (BitVec.ofNat 64 (ct1 ++ decoded.take 128).length) := by
    rw [BitVec.add_assoc, hct12_len]; exact Entails.rfl
  ipm have h1248_c consuming H11111 by h1248_s
  ipm have h1256_c consuming H1111 by h1256_s
  ipm have h1264_c consuming H111 by h1264_s
  ipm have h1272_c consuming H11 by h1272_s
  ipm have h1280_c consuming H1 by h1280_s
  ipm have h1288_c consuming H by h1288_s
  ipm have [hu2216_16, hu2232_104] consuming hu2216_120 by
    uninit_split_at (ab 0) (a := 2216) (b := 2232) (m1 := 16) (m2 := 104) rfl rfl (by omega)
  ipm goal apply by wpOps_v4Abi1_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inr ⟨ab 0 + 2208#64, ab 0 + 1248#64, pl.atomAddr ctLabelAtom.id, ab 0 + 576#64, ct1Buf',
        .full, .discarded, .full, .full, Authenticator.ctLabel, toBEBytes 8 ep, ct1 ++ decoded.take 128,
        pa9, sa9, rfl⟩⟩)))))))
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ekCc1_write]
  dsimp only [ProofLib.V4.Val.as64, sliceConcat3CallSpec]
  ipm goal split left [h2208_ep, hu2216_16, h1248_c, h1256_c, h1264_c, h1272_c, h1280_c, h1288_c, hroCt, h576_ep, hct1Full, hheap9]
  · ipm update hu2208_8 consuming h2208_ep by
      AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := u64ToBeBytes ep) (len := 8) Entails.rfl (by simp [u64ToBeBytes]) rfl
    have hu2208_join : ptsToUninit (ab 0 + 2208#64) 8 ∗ ptsToUninit (ab 0 + 2216#64) 16 ⊢
        ptsToUninit (ab 0 + 2208#64) 24 := by
      rw [show (24 : Nat) = 8 + 16 by rfl, ptsToUninit_add (by omega), BitVec.add_assoc]; exact Entails.rfl
    ipm have hu2208_24 consuming [hu2208_8, hu2216_16] by hu2208_join
    ipm goal apply by AtomSep.bupd_intro _
    ipm frame [hu2208_24, h1248_c, h1256_c, h1264_c, h1272_c, h1280_c, h1288_c, hroCt, h576_ep, hct1Full, hheap9]
    ipm goal pure
    refine ⟨by bv_omega, rfl, rfl, by bv_omega, by bv_omega,
      by rw [hctLab_len]; omega, by rw [hbe_len]; bv_omega, by rw [hct12_len]; omega,
      by rw [hctLab_len, hbe_len, hct12_len]; decide,
      by rw [hctLab_len, hbe_len, hct12_len, show 35 + 8 + 1088 = 1131 from rfl]; omega,
      by rw [hctLab_len, hbe_len, hct12_len, show 35 + 8 + 1088 = 1131 from rfl]; omega⟩
  · ipm intro pure _, [hctMacVec, h1248_c, h1256_c, h1264_c, h1272_c, h1280_c, h1288_c, _, h576_ep, hct1Full, hheap10]
    ipm have exists cmCap, exists cmBuf, [pure hcmMeta, hcmCapU64, hcmBufU64, hcmLenU64, hcmBufOwn] consuming hctMacVec by
      spqrByteVecOwn_eq m.Block (ab 0 + 2208#64) .full ctMacData
    rcases hcmMeta with ⟨_, hcm_le, hcm_63, hcm_ne, hcmBuf_bnd⟩
    have hcmBufUnpack : (if cmCap = 0 then AtomSep.emp else ptsTo cmBuf .full ctMacData ∗
        if Dfrac.full = Dfrac.full then
          ptsToUninit (cmBuf + BitVec.ofNat 64 ctMacData.length) (cmCap - ctMacData.length) ∗
            m.Block cmBuf cmCap
        else AtomSep.emp) ⊢
        ptsTo cmBuf .full ctMacData ∗
        ptsToUninit (cmBuf + BitVec.ofNat 64 ctMacData.length) (cmCap - ctMacData.length) ∗
        m.Block cmBuf cmCap := by
      rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
    ipm have [hcmPts, hcmUninit, hcmBlk] consuming hcmBufOwn by hcmBufUnpack
    have h2216_cm : ptsToU64 (ab 0 + 2208#64 + 8#64) .full cmBuf ⊢ ptsToU64 (ab 0 + 2216#64) .full cmBuf := by
      rw [BitVec.add_assoc]; exact Entails.rfl
    have h2224_cm : ptsToU64 (ab 0 + 2208#64 + 16#64) .full (BitVec.ofNat 64 ctMacData.length) ⊢
        ptsToU64 (ab 0 + 2224#64) .full 1131#64 := by
      rw [BitVec.add_assoc, hctMacData_len]; exact Entails.rfl
    ipm have hcmBufU64 consuming hcmBufU64 by h2216_cm
    ipm have hcmLenU64 consuming hcmLenU64 by h2224_cm
    v5_ipm_do prog_steps_block
    -- B17 call 14: libcrux_hmac_sha256(0, mkBuf, 32, cmBuf, 1131, 1, 32, sret = ab 0 + 1248)
    let pa10 := pa9 - optAllocPhysCost 1131
    let sa10 := sa9 - optAllocSlotsCost 1131
    have hheap10_n : m.Heap (pa9 - optAllocPhysCost (Authenticator.ctLabel.length + (toBEBytes 8 ep).length + (ct1 ++ decoded.take 128).length))
        (sa9 - optAllocSlotsCost (Authenticator.ctLabel.length + (toBEBytes 8 ep).length + (ct1 ++ decoded.take 128).length)) ⊢
        m.Heap pa10 sa10 := by
      rw [hctLab_len, hbe_len, hct12_len]; exact Entails.rfl
    ipm have hheap10 consuming hheap10 by hheap10_n
    ipm goal apply by wpOps_v4Abi0_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, ab 0 + 1248#64, mkBuf, cmBuf, .full, .full, auth'.macKey, ctMacData, pa10, sa10, rfl⟩)))))))))))
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ekCc10_write]
    dsimp only [ProofLib.V4.Val.as64, libcruxHmacSha256CallSpec]
    ipm goal split left [h1248_c, h1256_c, h1264_c, hmkPts, hcmPts, hheap10]
    · ipm update hu1248_8 consuming h1248_c by
        AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := leBytes64 (pl.atomAddr ctLabelAtom.id)) (len := 8) Entails.rfl (by simp [leBytes64]) rfl
      ipm update hu1256_8 consuming h1256_c by
        AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := leBytes64 (BitVec.ofNat 64 Authenticator.ctLabel.length)) (len := 8) Entails.rfl (by simp [leBytes64]) rfl
      ipm update hu1264_8 consuming h1264_c by
        AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := leBytes64 (ab 0 + 576#64)) (len := 8) Entails.rfl (by simp [leBytes64]) rfl
      have hu1248_24_j : ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1248#64 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 1248#64 + 16#64) 8 ⊢ ptsToUninit (ab 0 + 1248#64) 24 := by
        rw [show (24 : Nat) = 8 + (8 + 8) by rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          BitVec.add_assoc (ab 0 + 1248#64) 8#64 8#64]; exact Entails.rfl
      ipm have hu1248_24 consuming [hu1248_8, hu1256_8, hu1264_8] by hu1248_24_j
      ipm goal apply by AtomSep.bupd_intro _
      ipm frame [hu1248_24, hmkPts, hcmPts, hheap10]
      ipm goal pure
      refine ⟨by decide, rfl, by rw [hmk'_len], rfl, by rw [hctMacData_len], by decide, rfl, rfl,
        by rw [hmk'_len]; omega, by rw [hctMacData_len]; omega,
        by rw [hmk'_len]; omega, by rw [hctMacData_len]; omega,
        by bv_omega, by bv_omega, by dsimp only [pa10]; omega, by dsimp only [sa10]; omega⟩
    · ipm intro hHmacPost
      ipm have exists pa11, exists sa11, [pure hHmacPure, hcompMacVec, hmkPts, hcmPts, hheap11] from hyp hHmacPost
      rcases hHmacPure with ⟨hpa11, hsa11⟩
      v5_ipm_do prog_steps_block
      have hcm_ne_b : (BitVec.ofNat 64 cmCap == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr ?_
        intro heq
        have h0' := congrArg BitVec.toNat heq
        rw [hctMacData_len] at hcm_le
        simp only [BitVec.toNat_ofNat] at h0'; omega
      rw [hcm_ne_b, ite_eq_right (fun h => by cases h)]
      ipm goal apply by ek_panic_b18_ok deps a0 decBuf macBuf ct2Buf ss0Buf ssBuf cmBuf
        cmCap pa11 sa11 ep ctMacData (decoded.drop 128) ((hmacWith F auth'.macKey ctMacData).take 32)
        ab (∃ₛ P : SepProp, P) hcm_le hcm_63 hcm_ne hep_max
        (by rw [List.length_drop]; omega)
        (by simp [CryptoVerification.LibsignalSpqrV1.length_hmacWith])
        hcmp_false
      ipm frame [h8, h48, h64, hcompMacVec, hcmPts, hcmUninit, hcmBlk, hMacPts, hheap11, habort]
      ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _

private theorem ek_panic_b13_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (a0 decBuf macBuf ct2Buf dkBuf ct1Buf : BitVec 64) (decCap ct1Cap pa4 sa4 : Nat)
    (ep : Epoch) (auth0 : Authenticator) (dk ct1 decoded : List (BitVec 8))
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (ab : AllocaId → BitVec 64) (R : SepProp)
    (hab_mod : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (hmac_bnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (_hdk_ne : dkBuf ≠ 0#64) (hdkBuf_bnd : dkBuf.toNat + 2400 ≤ 2 ^ 64)
    (hct1_le : ct1.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63)
    (hct1_ne : ct1Buf ≠ 0#64) (hct1Buf_bnd : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (hroBnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
      (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
      (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hep_max : ep = BitVec.allOnes 64)
    (hrk_len : auth0.rootKey.length = 32) (hmk_len : auth0.macKey.length = 32)
    (_hdk_len : dk.length = 2400) (hct1_len : ct1.length = 960)
    (hdec160 : decoded.length = 160)
    (hdkv : dkVec.toList = dk) (hct1v : ct1Vec.toList = ct1) (hct2v : ct2Vec.toList = decoded.take 128)
    (hcmp_false :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := Authenticator.update F auth0 ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128))).take 32
      (compare_prefix (decoded.drop 128) computedMac != 0#8) = false)
    (hpa4 : mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
      deps.authUpdatePhysNeed auth0 + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed ≤ pa4)
    (hsa4 : mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
      deps.authUpdateSlotsNeed auth0 + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed ≤ sa4) :
    ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
    ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
    ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
    ptsTo (ab 0) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 8#64) .full (leBytes64 160#64) ∗
    ptsToUninit (ab 0 + 16#64) 24 ∗
    ptsTo (ab 0 + 48#64) .full (leBytes64 macBuf) ∗
    ptsTo (ab 0 + 56#64) .full (leBytes64 ct1Buf) ∗
    ptsTo (ab 0 + 64#64) .full (leBytes64 ep) ∗
    ptsToUninit (ab 0 + 496#64) 672 ∗
    AuthenticatorOwn m.Block (ab 0 + 1168#64) .full auth0 ∗
    ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
    ptsToU64 (ab 0 + 1224#64) .full ct1Buf ∗
    ptsTo (ab 0 + 1232#64) .full (leBytes64 960#64) ∗
    ptsToUninit (ab 0 + 1240#64) 8 ∗
    ptsTo (ab 0 + 1248#64) .full ct1 ∗
    ptsTo (ab 0 + 2208#64) .full (decoded.take 128) ∗
    ptsToUninit (ab 0 + 2336#64) 64 ∗
    ptsTo dkBuf .full dk ∗
    ptsTo ct1Buf .full ct1 ∗
    ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ∗
    m.Block ct1Buf ct1Cap ∗
    ptsTo ct2Buf .full (decoded.take 128) ∗
    ptsTo macBuf .full (decoded.drop 128) ∗
    m.Heap pa4 sa4 ∗ abortPre ∗ R ⊢
    wpBlockTerm arm64V4Arch ProofLib.V4.LeakModel.erased (ekPanicEnvCtx deps abortPre) {}
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2 ab
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 13
      [.int .w64 (ab 0 + 2400#64), .int .w64 a0, .int .w64 decBuf, .int .w64 ep,
       .int .w64 32#64, .int .w64 ct2Buf, .int .w64 (BitVec.ofNat 64 decCap), .int .w64 dkBuf] := by
  ipm enter as [hroScka, hroZero, hroCt, h0, h8, hu16_24, h48, h56, h64, hu496_672,
    hauthStack, hct1CapS, hct1BufS, hct1LenS, hu1240_8, hct1StackPts, hct2StackPts, hu2336_64,
    hdkPts, hct1Pts, hct1Uninit, hct1Blk, hct2HeapPts, hMacPts, hheap4, habort, hR]
  ipm have [hu16_8, hu24_16] consuming hu16_24 by
    uninit_split_at (ab 0) (a := 16) (b := 24) (m1 := 8) (m2 := 16) rfl rfl (by omega)
  ipm have [hu24_8, hu32_8] consuming hu24_16 by
    uninit_split_at (ab 0) (a := 24) (b := 32) (m1 := 8) (m2 := 8) rfl rfl (by omega)
  have hu2336_split : ptsToUninit (ab 0 + 2336#64) 64 ⊢
      ptsToUninit (ab 0 + 2336#64) 8 ∗ ptsToUninit (ab 0 + 2344#64) 32 ∗ ptsToUninit (ab 0 + 2376#64) 24 := by
    refine Entails.trans (uninit_split_at (ab 0) (a := 2336) (b := 2344) (m1 := 8) (m2 := 56) rfl rfl (by omega)) ?_
    exact AtomSep.sepConj_mono Entails.rfl (uninit_split_at (ab 0) (a := 2344) (b := 2376) (m1 := 32) (m2 := 24) rfl rfl (by omega))
  ipm have [hu2336_8, hu2344_32, hu2376_24] consuming hu2336_64 by hu2336_split
  v5_ipm_do (prog_enter; prog_steps_block)
  -- B13 call 6: mlKemDecaps(dkBuf, ab 0 + 1248, ab 0 + 2208, sret = ab 0 + 2344)
  have hdk_eq : ptsTo dkBuf .full dk ⊢ ptsTo dkBuf .full dkVec.toList := by rw [hdkv]; exact Entails.rfl
  have hct1_eq : ptsTo (ab 0 + 1248#64) .full ct1 ⊢ ptsTo (ab 0 + 1248#64) .full ct1Vec.toList := by rw [hct1v]; exact Entails.rfl
  have hct2_eq : ptsTo (ab 0 + 2208#64) .full (decoded.take 128) ⊢ ptsTo (ab 0 + 2208#64) .full ct2Vec.toList := by rw [hct2v]; exact Entails.rfl
  ipm have hdkPtsV consuming hdkPts by hdk_eq
  ipm have hct1StackPtsV consuming hct1StackPts by hct1_eq
  ipm have hct2StackPtsV consuming hct2StackPts by hct2_eq
  ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dkBuf, ab 0 + 1248#64, ab 0 + 2208#64, ab 0 + 2344#64, .full, .full, .full, dkVec, ct1Vec, ct2Vec, rfl⟩))))))
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ekCc7_write]
  dsimp only [ProofLib.V4.Val.as64, mlKemDecapsCallSpec]
  ipm goal split left [hdkPtsV, hct1StackPtsV, hct2StackPtsV, hu2344_32]
  · ipm frame!
  · ipm intro [hdkPtsV, hct1StackPtsV, hct2StackPtsV, hss0StackPts]
    -- B13 call 4: shim, call 5: alloc(32, 1) for ss0Buf
    ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, rustNoAllocShimSpec]
    ipm goal split left []
    · ipm goal assumption
    · ipm intro _
      v5_ipm_do prog_steps_block
      ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa4, sa4, rfl⟩)))))
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [ekCc6_write]
      dsimp only [ProofLib.V4.Val.as64, rdlAllocSpec]
      ipm goal split left [hheap4]
      · ipm frame!
        refine ⟨by decide, by omega, by omega⟩
      · ipm intro pure ss0Buf, [pure hSs0Meta, huSs0_32, hSs0Blk, hheap5]
        rcases hSs0Meta with ⟨hss0_ne, hss0_al, hss0_va, hss0_bnd⟩
        v5_ipm_do prog_steps_block
        have hss0_ne_b : (ss0Buf == 0#64) = false := beq_eq_false_iff_ne.mpr hss0_ne
        rw [hss0_ne_b, ite_eq_right (fun h => by cases h)]
        -- B14: copy ss0 (32B) to ss0Buf, build slice_concat2 args, call slice_concat2 + alloc_zeroed(32, 1)
        have hss0_len : (K.decaps dkVec ct1Vec ct2Vec).toList.length = 32 := (K.decaps dkVec ct1Vec ct2Vec).2
        have h2344_sp : ptsTo (ab 0 + 2344#64) .full (K.decaps dkVec ct1Vec ct2Vec).toList =
            (ptsTo (ab 0 + 2344#64) .full (leBytes128 (word128OfBytesLE (K.decaps dkVec ct1Vec ct2Vec).toList 0)) ∗
             ptsTo (ab 0 + 2360#64) .full (leBytes128 (word128OfBytesLE (K.decaps dkVec ct1Vec ct2Vec).toList 16))) := by
          rw [ptsTo_32_split (ab 0 + 2344#64) hss0_len, BitVec.add_assoc]; rfl
        ipm have [hss0_lo, hss0_hi] consuming hss0StackPts by h2344_sp
        have huSs0_sp : ptsToUninit ss0Buf (32#64).toNat ⊢
            ptsToUninit ss0Buf 16 ∗ ptsToUninit (ss0Buf + 16#64) 16 := by
          change ptsToUninit ss0Buf (16 + 16) ⊢ _
          rw [ptsToUninit_add (by omega)]; exact Entails.rfl
        ipm have [huSs0_lo, huSs0_hi] consuming huSs0_32 by huSs0_sp
        v5_ipm_do prog_enter
        ipm update hu1248_960 consuming hct1StackPtsV by
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl ct1Vec.2 rfl
        ipm update hu2208_128 consuming hct2StackPtsV by
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl ct2Vec.2 rfl
        have hu1248_sp : ptsToUninit (ab 0 + 1248#64) 960 ⊢
            ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
            ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
            ptsToUninit (ab 0 + 1280#64) 928 := by
          refine Entails.trans (uninit_split_at (ab 0) (a := 1248) (b := 1256) (m1 := 8) (m2 := 952) rfl rfl (by omega)) ?_
          refine AtomSep.sepConj_mono Entails.rfl ?_
          refine Entails.trans (uninit_split_at (ab 0) (a := 1256) (b := 1264) (m1 := 8) (m2 := 944) rfl rfl (by omega)) ?_
          refine AtomSep.sepConj_mono Entails.rfl ?_
          refine Entails.trans (uninit_split_at (ab 0) (a := 1264) (b := 1272) (m1 := 8) (m2 := 936) rfl rfl (by omega)) ?_
          exact AtomSep.sepConj_mono Entails.rfl (uninit_split_at (ab 0) (a := 1272) (b := 1280) (m1 := 8) (m2 := 928) rfl rfl (by omega))
        ipm have [hu1248_8, hu1256_8, hu1264_8, hu1272_8, hu1280_928] consuming hu1248_960 by hu1248_sp
        ipm have [hu2208_8, hu2216_120] consuming hu2208_128 by
          uninit_split_at (ab 0) (a := 2208) (b := 2216) (m1 := 8) (m2 := 120) rfl rfl (by omega)
        v5_ipm_do prog_steps_block
        -- Join ss0Buf (2x16B -> 32B)
        have hss0_join :
            ptsTo ss0Buf .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (K.decaps dkVec ct1Vec ct2Vec).toList 0))) ∗
            ptsTo (ss0Buf + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (K.decaps dkVec ct1Vec ct2Vec).toList 16))) ⊢
            ptsTo ss0Buf .full (K.decaps dkVec ct1Vec ct2Vec).toList := by
          dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
          rw [ptsTo_32_split ss0Buf hss0_len]; exact Entails.rfl
        ipm have hss0HeapPts consuming [H11111, H1111] by hss0_join
        -- B14 call 8: slice_concat2(sret = ab 0 + 2344, slices = ab 0 + 1248, n = 2)
        have hsym7 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 7 = pl.atomAddr sckaLabelAtom.id := by
          have h1 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 7 =
              pl.atomAddr sckaLabelAtom.id + 0#64 + 0#64 := rfl
          rw [h1, BitVec.add_zero, BitVec.add_zero]
        have hbe_ep : leBytes64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 ep) = u64ToBeBytes ep := by
          rw [hep_max]; decide
        ipm goal apply by wpOps_v4Abi1_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl
            ⟨ab 0 + 2344#64, ab 0 + 1248#64, pl.atomAddr sckaLabelAtom.id, ab 0 + 2208#64,
             .full, .discarded, .full, sckaKeyInfoPrefix, u64ToBeBytes ep,
             pa4 - mallocPhysCost 32, sa4 - mallocSlotsCost 32, rfl⟩⟩)))))))
        dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [ekCc1_write]
        dsimp only [ProofLib.V4.Val.as64, sliceConcat2CallSpec]
        have hscka_len : sckaKeyInfoPrefix.length = 33 := by decide
        have hbe_len : (u64ToBeBytes ep).length = 8 := by rw [hep_max]; decide
        ipm goal split left [hss0_lo, hss0_hi, H111111, H11, H1, H, H111, hroScka, hheap5]
        · have hlen16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128, leBytes64]
          ipm update hu2344_16 consuming hss0_lo by
            AtomSep.spatial_ptsTo_bupd_uninit_0 (len := 16) Entails.rfl (hlen16 _) rfl
          ipm update hu2360_16 consuming hss0_hi by
            AtomSep.spatial_ptsTo_bupd_uninit_0 (len := 16) Entails.rfl (hlen16 _) rfl
          ipm have hu2344_32 consuming [hu2344_16, hu2360_16] by
            AtomSep.ptsToUninit_coalesce_entails (by bv_omega : (ab 0 + 2344#64) + 16#64 = ab 0 + 2360#64)
          ipm have [hu2344_24, _] consuming hu2344_32 by
            uninit_split_at (ab 0) (a := 2344) (b := 2368) (m1 := 24) (m2 := 8) rfl rfl (by omega)
          ipm goal apply by AtomSep.bupd_intro _
          have h1248_n : ptsTo (ab 0 + 1248#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 (arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 7))) ⊢
              ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr sckaLabelAtom.id) := by
            dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [hsym7]; exact Entails.rfl
          have h1256_n : ptsTo (ab 0 + 1256#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 33#64)) ⊢
              ptsToU64 (ab 0 + 1248#64 + 8#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) := by
            dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [hscka_len, BitVec.add_assoc]; exact Entails.rfl
          have h1264_n : ptsTo (ab 0 + 1264#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 (ab 0 + 2208#64))) ⊢
              ptsToU64 (ab 0 + 1248#64 + 16#64) .full (ab 0 + 2208#64) := by
            dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [BitVec.add_assoc]; exact Entails.rfl
          have h1272_n : ptsTo (ab 0 + 1272#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 8#64)) ⊢
              ptsToU64 (ab 0 + 1248#64 + 24#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) := by
            dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [hbe_len, BitVec.add_assoc]; exact Entails.rfl
          have h2208_n : ptsTo (ab 0 + 2208#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 ep))) ⊢
              ptsTo (ab 0 + 2208#64) .full (u64ToBeBytes ep) := by
            dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [hbe_ep]; exact Entails.rfl
          ipm have h1248 consuming H111111 by h1248_n
          ipm have h1256 consuming H11 by h1256_n
          ipm have h1264 consuming H1 by h1264_n
          ipm have h1272 consuming H by h1272_n
          ipm have h2208 consuming H111 by h2208_n
          have hheap5_n : m.Heap (pa4 - mallocPhysCost (32#64).toNat) (sa4 - mallocSlotsCost (32#64).toNat) ⊢
              m.Heap (pa4 - mallocPhysCost 32) (sa4 - mallocSlotsCost 32) := Entails.rfl
          ipm have hheap5 consuming hheap5 by hheap5_n
          ipm frame [hu2344_24, h1248, h1256, h1264, h1272, h2208, hroScka, hheap5]
          ipm goal pure
          refine ⟨rfl, rfl, rfl, by bv_omega, by bv_omega, by omega, by bv_omega, by rw [hscka_len, hbe_len]; decide,
            by rw [hscka_len, hbe_len, show 33 + 8 = 41 from rfl]; omega,
            by rw [hscka_len, hbe_len, show 33 + 8 = 41 from rfl]; omega⟩
        · ipm intro pure _, [hinfoVec, h1248, h1256, h1264, h1272, _, h2208_ep, hheap6]
          ipm have exists infoCap, exists infoBuf, [pure hinfoMeta, hinfoCapU64, hinfoBufU64, hinfoLenU64, hinfoBufOwn] consuming hinfoVec by
            spqrByteVecOwn_eq m.Block (ab 0 + 2344#64) .full (sckaKeyInfoPrefix ++ u64ToBeBytes ep)
          rcases hinfoMeta with ⟨_, hinfo_le, hinfo_63, hinfo_ne, hinfoBuf_bnd⟩
          have hinfo_len : (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length = 41 := by rw [List.length_append, hscka_len, hbe_len]
          have hinfoBufUnpack : (if infoCap = 0 then AtomSep.emp else ptsTo infoBuf .full (sckaKeyInfoPrefix ++ u64ToBeBytes ep) ∗
              if Dfrac.full = Dfrac.full then
                ptsToUninit (infoBuf + BitVec.ofNat 64 (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length) (infoCap - (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length) ∗
                  m.Block infoBuf infoCap
              else AtomSep.emp) ⊢
              ptsTo infoBuf .full (sckaKeyInfoPrefix ++ u64ToBeBytes ep) ∗
              ptsToUninit (infoBuf + BitVec.ofNat 64 (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length) (infoCap - (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length) ∗
              m.Block infoBuf infoCap := by
            rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
          ipm have [hinfoPts, hinfoUninit, hinfoBlk] consuming hinfoBufOwn by hinfoBufUnpack
          have h2352 : ptsToU64 (ab 0 + 2344#64 + 8#64) .full infoBuf ⊢ ptsToU64 (ab 0 + 2352#64) .full infoBuf := by
            rw [BitVec.add_assoc]; exact Entails.rfl
          have h2360 : ptsToU64 (ab 0 + 2344#64 + 16#64) .full (BitVec.ofNat 64 (sckaKeyInfoPrefix ++ u64ToBeBytes ep).length) ⊢
              ptsToU64 (ab 0 + 2360#64) .full 41#64 := by
            rw [BitVec.add_assoc, hinfo_len]; exact Entails.rfl
          ipm have hinfoBufU64 consuming hinfoBufU64 by h2352
          ipm have hinfoLenU64 consuming hinfoLenU64 by h2360
          v5_ipm_do prog_steps_block
          -- B14 call 4: shim, call 9: alloc_zeroed(32, 1) for ssBuf
          ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
          dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, rustNoAllocShimSpec]
          ipm goal split left []
          · ipm goal assumption
          · ipm intro _
            v5_ipm_do prog_steps_block
            ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨rfl, rfl, pa4 - mallocPhysCost 32 - optAllocPhysCost 41, sa4 - mallocSlotsCost 32 - optAllocSlotsCost 41, rfl⟩))))))))
            dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            rw [ekCc6_write]
            dsimp only [ProofLib.V4.Val.as64, rdlAllocZeroedSpec]
            ipm goal split left [hheap6]
            · rw [hscka_len, hbe_len]
              ipm frame!
              refine ⟨by decide, by omega, by omega⟩
            · ipm intro pure ssBuf, [pure hSsMeta, hSsPts, hSsBlk, hheap7]
              rcases hSsMeta with ⟨hss_ne, hss_al, hss_va, hss_bnd⟩
              v5_ipm_do prog_steps_block
              have hss_ne_b : (ssBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hss_ne
              rw [hss_ne_b, ite_eq_right (fun h => by cases h)]
              -- B15: hkdf_to_slice + Authenticator::update + check ct1Cap - 960 < 128
              v5_ipm_do (prog_enter; prog_steps_block)
              have hsym10 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 10 = pl.atomAddr zeroSalt32Atom.id := by
                have h1 : arm64V4Arch.symAddr (ekPanicEnvCtx deps abortPre) 10 =
                    pl.atomAddr zeroSalt32Atom.id + 0#64 + 0#64 := rfl
                rw [h1, BitVec.add_zero, BitVec.add_zero]
              let pa7 := pa4 - mallocPhysCost 32 - optAllocPhysCost 41 - mallocPhysCost 32
              let sa7 := sa4 - mallocSlotsCost 32 - optAllocSlotsCost 41 - mallocSlotsCost 32
              have hheap7_n : m.Heap (pa4 - mallocPhysCost 32 - optAllocPhysCost 41 - mallocPhysCost (32#64).toNat)
                  (sa4 - mallocSlotsCost 32 - optAllocSlotsCost 41 - mallocSlotsCost (32#64).toNat) ⊢
                  m.Heap pa7 sa7 := Entails.rfl
              ipm have hheap7 consuming hheap7 by hheap7_n
              -- B15 call 11: hkdf_to_slice(zeroSalt32, 32, ss0Buf, 32, infoBuf, 41, ssBuf, 32)
              ipm goal apply by wpOps_v4Abi1_bupd_wand (envCtx := ekPanicEnvCtx deps abortPre)
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨rfl, rfl, pa7, sa7, pl.atomAddr zeroSalt32Atom.id, ss0Buf, infoBuf, ssBuf,
                   .discarded, .full, .full, List.replicate 32 0#8,
                   (K.decaps dkVec ct1Vec ct2Vec).toList, sckaKeyInfoPrefix ++ u64ToBeBytes ep, 32, rfl⟩)))))))))
              dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              rw [ekCc8_write]
              dsimp only [ProofLib.V4.Val.as64, hkdfToSliceCallSpec]
              ipm goal split left [hheap7, hroZero, hss0HeapPts, hinfoPts, hSsPts]
              · ipm update huSs_32 consuming hSsPts by
                  AtomSep.spatial_ptsTo_bupd_uninit_0 (bs := List.replicate (32#64).toNat 0#8) (len := 32) Entails.rfl (by decide) rfl
                ipm goal apply by AtomSep.bupd_intro _
                ipm frame [hheap7, hroZero, hss0HeapPts, hinfoPts, huSs_32]
                ipm goal pure
                refine ⟨by rw [hsym10], by decide, by bv_omega, by rw [hss0_len],
                  by bv_omega, by rw [hinfo_len], by bv_omega, rfl,
                  by decide, by rw [hss0_len]; decide, by rw [hinfo_len]; decide, by decide,
                  by simp; omega, by rw [hss0_len]; bv_omega, by rw [hinfo_len]; omega, by bv_omega⟩
              · ipm intro pure _, [hheap7, _, hss0HeapPts, hinfoPts, hssPts]
                v5_ipm_do prog_steps_block
                -- B15 call 12: Authenticator::update(ab 0 + 1168, ep, ssBuf, 32)
                let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8)
                  (K.decaps dkVec ct1Vec ct2Vec).toList (sckaKeyInfoPrefix ++ u64ToBeBytes ep) 32
                have hss_len : ss.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32
                ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨rfl, rfl, ab 0 + 1168#64, ssBuf, .full, auth0, ep, ss, pa7, sa7, by omega, rfl⟩))))))))))
                dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                rw [ekCc9_write]
                dsimp only [ProofLib.V4.Val.as64, authUpdateCallSpec]
                ipm goal split left [hauthStack, hssPts, hheap7]
                · ipm frame [hauthStack, hssPts, hheap7]
                  ipm goal pure
                  refine ⟨rfl, rfl, by bv_omega, by rw [hss_len],
                    by bv_omega, by bv_omega, by rw [hss_len]; bv_omega,
                    by rw [hrk_len, hss_len]; decide,
                    by dsimp only [pa7]; omega, by dsimp only [sa7]; omega⟩
                · ipm intro hAuthPost
                  ipm have exists pa8, exists sa8, [pure hAuthPure, hauthStack', hssPts, hheap8] from hyp hAuthPost
                  rcases hAuthPure with ⟨hpa8, hsa8⟩
                  v5_ipm_do prog_steps_block
                  by_cases hcap : (BitVec.ofNat 64 ct1Cap - 960#64).ule 127#64 = true
                  · -- B74: do_reserve_grow on ct1 (ab 0 + 1216), then B17
                    rw [hcap]; simp only [↓reduceIte]
                    have hct1Cap_le : ct1Cap ≤ 1087 := by
                      have hule : (BitVec.ofNat 64 ct1Cap - 960#64).toNat ≤ 127 := by
                        simpa [BitVec.ule] using hcap
                      bv_omega
                    v5_ipm_do (prog_enter; prog_steps_block)
                    ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨rfl, rfl, ab 0 + 1216#64, ct1Buf, 1, 1, ct1Cap, ct1, pa8, sa8, rfl⟩))))))))))))))
                    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                    rw [ekCc14_write]
                    dsimp only [ProofLib.V4.Val.as64, doReserveGrowSpec]
                    let ct1Cap' := VerifiedLibraries.RustStd.rawVecGrowCapGen 1 ct1Cap ((960#64).toNat + (128#64).toNat)
                    have hgrow_lo : 1088 ≤ ct1Cap' :=
                      VerifiedLibraries.RustStd.rawVecGrowCapGen_ge_req 1 ct1Cap _
                    have hgrow_hi : ct1Cap' ≤ 2174 := by
                      dsimp only [ct1Cap', VerifiedLibraries.RustStd.rawVecGrowCapGen,
                        VerifiedLibraries.RustStd.Pure.rawVecGrowCapGen,
                        VerifiedLibraries.RustStd.Pure.rawVecMinNonZeroCap]
                      change ((960 + 128).max (2 * ct1Cap)).max 8 ≤ 2174
                      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
                    have hrc_p : reallocPhysCost (1 * ct1Cap') ≤ maxUpTo reallocPhysCost 2174 :=
                      le_maxUpTo reallocPhysCost (by omega)
                    have hrc_s : reallocSlotsCost (1 * ct1Cap') ≤ maxUpTo reallocSlotsCost 2174 :=
                      le_maxUpTo reallocSlotsCost (by omega)
                    have h1mul_u : ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ⊢
                        ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1.length) (1 * ct1Cap - ct1.length) := by
                      rw [Nat.one_mul]; exact Entails.rfl
                    have h1mul_b : m.Block ct1Buf ct1Cap ⊢ m.Block ct1Buf (1 * ct1Cap) := by
                      rw [Nat.one_mul]; exact Entails.rfl
                    ipm have hct1Uninit consuming hct1Uninit by h1mul_u
                    ipm have hct1Blk consuming hct1Blk by h1mul_b
                    ipm goal split left [hct1CapS, hct1BufS, hct1Pts, hct1Uninit, hct1Blk, hheap8]
                    · have h1224 : ptsToU64 (ab 0 + 1224#64) .full ct1Buf ⊢ ptsToU64 (ab 0 + 1216#64 + 8#64) .full ct1Buf := by
                        rw [BitVec.add_assoc]; exact Entails.rfl
                      ipm have hct1BufS consuming hct1BufS by h1224
                      ipm frame [hct1CapS, hct1BufS, hct1Pts, hct1Uninit, hct1Blk, hheap8]
                      ipm goal pure
                      have hmax_ge : MAX_MALLOC_REQ ≥ 2174 := by decide
                      refine ⟨rfl, by bv_omega, rfl, rfl, by omega, by omega, by omega, by omega, hct1_ne,
                        by omega, by omega,
                        by dsimp only [pa7, ct1Cap'] at hpa8 hrc_p; omega,
                        by dsimp only [sa7, ct1Cap'] at hsa8 hrc_s; omega⟩
                    · ipm intro hGrowPost
                      ipm have exists ct1Buf', [pure hGrowMeta, hct1CapS', hct1BufS', hct1Pts', hct1Uninit', hct1Blk', hheap9] from hyp hGrowPost
                      rcases hGrowMeta with ⟨hct1'_ne, _, _, hct1'_bnd⟩
                      have h1224' : ptsToU64 (ab 0 + 1216#64 + 8#64) .full ct1Buf' ⊢ ptsToU64 (ab 0 + 1224#64) .full ct1Buf' := by
                        rw [BitVec.add_assoc]; exact Entails.rfl
                      have hu1' : ptsToUninit (ct1Buf' + BitVec.ofNat 64 ct1.length) (1 * ct1Cap' - ct1.length) ⊢
                          ptsToUninit (ct1Buf' + BitVec.ofNat 64 ct1.length) (ct1Cap' - ct1.length) := by
                        rw [Nat.one_mul]; exact Entails.rfl
                      have hb1' : m.Block ct1Buf' (1 * ct1Cap') ⊢ m.Block ct1Buf' ct1Cap' := by
                        rw [Nat.one_mul]; exact Entails.rfl
                      ipm have hct1BufS' consuming hct1BufS' by h1224'
                      ipm have hct1Uninit' consuming hct1Uninit' by hu1'
                      ipm have hct1Blk' consuming hct1Blk' by hb1'
                      v5_ipm_do prog_steps_block
                      have hdec960 : ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w64
                          (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 (leBytes64 960#64))) = .int .w64 960#64 := by
                        simp only [ProofLib.V4.Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero,
                          word64OfBytesLE, leBytes64]
                        decide
                      rw [hdec960]
                      ipm goal apply by ek_panic_b17_ok deps a0 decBuf macBuf ct2Buf ct1Buf' ss0Buf ssBuf infoBuf
                        ct1Cap' infoCap
                        (pa8 - reallocPhysCost (1 * ct1Cap') + freePhysRefund (1 * ct1Cap))
                        (sa8 - reallocSlotsCost (1 * ct1Cap'))
                        ep auth0 ct1 decoded dkVec ct1Vec ct2Vec ab (∃ₛ P : SepProp, P)
                        hab_mod hab_bnd hmac_bnd hct2_bnd hgrow_lo (by omega) hct1'_ne (by omega)
                        hroBnd.2.2 hep_max hrk_len hmk_len hct1_len hdec160 hcmp_false
                        (by dsimp only [pa7] at hpa8; omega) (by dsimp only [sa7] at hsa8; omega)
                      have h56_eq : ptsTo (ab 0 + 56#64) .full (ProofLib.V4.Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 ct1Buf')) ⊢
                          ptsTo (ab 0 + 56#64) .full (leBytes64 ct1Buf') := by
                        rw [show ProofLib.V4.Val.encodeLE ProofLib.V4.MemW.w64 (.int .w64 ct1Buf') = leBytes64 ct1Buf' from rfl]
                        exact Entails.rfl
                      ipm have h56 consuming H by h56_eq
                      ipm frame [hroCt, h0, h8, h48, h56, h64, hu496_672, hauthStack', hct1CapS', hct1BufS', hct1LenS,
                        h1248, h1256, h1264, h1272, hu1280_928, h2208_ep, hu2216_120,
                        hinfoCapU64, hinfoBufU64, hinfoLenU64,
                        hct1Pts', hct1Uninit', hct1Blk', hct2HeapPts, hMacPts, hheap9, habort]
                      ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _
                  · -- B16 directly (1088 ≤ ct1Cap), then B17
                    have hcap_f : (BitVec.ofNat 64 ct1Cap - 960#64).ule 127#64 = false := Bool.eq_false_iff.mpr hcap
                    rw [hcap_f, ite_eq_right (fun h => by cases h)]
                    have hct1Cap_ge : 1088 ≤ ct1Cap := by
                      have hgt : ¬ ((BitVec.ofNat 64 ct1Cap - 960#64).toNat ≤ 127) := by
                        intro hle; exact hcap (by simpa [BitVec.ule] using hle)
                      bv_omega
                    v5_ipm_do (prog_enter; prog_steps_block)
                    ipm goal apply by ek_panic_b17_ok deps a0 decBuf macBuf ct2Buf ct1Buf ss0Buf ssBuf infoBuf
                      ct1Cap infoCap pa8 sa8 ep auth0 ct1 decoded dkVec ct1Vec ct2Vec ab (∃ₛ P : SepProp, P)
                      hab_mod hab_bnd hmac_bnd hct2_bnd hct1Cap_ge hct1_63 hct1_ne hct1Buf_bnd
                      hroBnd.2.2 hep_max hrk_len hmk_len hct1_len hdec160 hcmp_false
                      (by dsimp only [pa7] at hpa8; omega) (by dsimp only [sa7] at hsa8; omega)
                    ipm frame [hroCt, h0, h8, h48, h56, h64, hu496_672, hauthStack', hct1CapS, hct1BufS, hct1LenS,
                      h1248, h1256, h1264, h1272, hu1280_928, h2208_ep, hu2216_120,
                      hinfoCapU64, hinfoBufU64, hinfoLenU64,
                      hct1Pts, hct1Uninit, hct1Blk, hct2HeapPts, hMacPts, hheap8, habort]
                    ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _

private theorem ek_panic_b10_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (a0 a1 decBuf macBuf ct2Buf : BitVec 64) (decCap pa4 sa4 : Nat)
    (ep : Epoch) (auth0 : Authenticator) (dk ct1 decoded : List (BitVec 8))
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (ab : AllocaId → BitVec 64) (R : SepProp)
    (hab_mod : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (_ha1_al : a1.toNat % 8 = 0) (ha1_bnd : a1.toNat + 504 ≤ 2 ^ 64)
    (_hdecBuf_bnd : decBuf.toNat + 128 ≤ 2 ^ 64)
    (hmac_bnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (hroBnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
      (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
      (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hep_max : ep = BitVec.allOnes 64)
    (hrk_len : auth0.rootKey.length = 32) (hmk_len : auth0.macKey.length = 32)
    (hdk_len : dk.length = 2400) (hct1_len : ct1.length = 960)
    (hdec160 : decoded.length = 160)
    (hdkv : dkVec.toList = dk) (hct1v : ct1Vec.toList = ct1) (hct2v : ct2Vec.toList = decoded.take 128)
    (hcmp_false :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := Authenticator.update F auth0 ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128))).take 32
      (compare_prefix (decoded.drop 128) computedMac != 0#8) = false)
    (hpa4 : mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
      deps.authUpdatePhysNeed auth0 + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed ≤ pa4)
    (hsa4 : mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
      deps.authUpdateSlotsNeed auth0 + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed ≤ sa4) :
    ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
    ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
    ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
    ptsTo (ab 0) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 8#64) .full (leBytes64 160#64) ∗
    ptsToUninit (ab 0 + 16#64) 32 ∗
    ptsTo (ab 0 + 48#64) .full (leBytes64 macBuf) ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗
    ptsTo (ab 0 + 64#64) .full (leBytes64 ep) ∗
    ptsToUninit (ab 0 + 496#64) 1904 ∗
    AuthenticatorOwn m.Block a1 .full auth0 ∗
    SpqrByteVecOwn m.Block (a1 + 48#64) .full dk ∗
    SpqrByteVecOwn m.Block (a1 + 72#64) .full ct1 ∗
    ptsToU64 (a1 + 96#64) .full ep ∗
    ptsTo decBuf .full (decoded.take 128) ∗
    ptsToUninit ct2Buf 128 ∗
    ptsTo macBuf .full (decoded.drop 128) ∗
    m.Heap pa4 sa4 ∗ abortPre ∗ R ⊢
    wpBlockTerm arm64V4Arch ProofLib.V4.LeakModel.erased (ekPanicEnvCtx deps abortPre) {}
      GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2 ab
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp.spqrRecvCt2Chunk_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 10
      [.int .w64 ct2Buf, .int .w64 a1, .int .w64 (ab 0 + 2400#64), .int .w64 a0,
       .int .w64 decBuf, .int .w64 ep, .int .w64 32#64, .int .w64 (BitVec.ofNat 64 decCap)] := by
  ipm enter as [hroScka, hroZero, hroCt, h0, h8, hu16, h48, hu56, h64, hu496,
    hauthOwn, hdkOwn, hct1Own, hepOwn, hdecCt2Pts, huCt2, hMacPts, hheap4, habort, hR]
  -- Unpack dk and ct1 Vec headers on self (a1+48 and a1+72)
  ipm have exists dkCap, exists dkBuf, [pure hdkMeta, hdkCapU64, hdkBufU64, hdkLenU64, hdkBufOwn] consuming hdkOwn by
    spqrByteVecOwn_eq m.Block (a1 + 48#64) .full dk
  rcases hdkMeta with ⟨_, hdk_le, hdk_63, hdk_ne, hdkBuf_bnd⟩
  have hdkBufUnpack : (if dkCap = 0 then AtomSep.emp else ptsTo dkBuf .full dk ∗
      if Dfrac.full = Dfrac.full then
        ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap
      else AtomSep.emp) ⊢
      ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap := by
    rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
  ipm have [hdkPts, hdkUninit, hdkBlk] consuming hdkBufOwn by hdkBufUnpack
  ipm have exists ct1Cap, exists ct1Buf, [pure hct1Meta, hct1CapU64, hct1BufU64, hct1LenU64, hct1BufOwn] consuming hct1Own by
    spqrByteVecOwn_eq m.Block (a1 + 72#64) .full ct1
  rcases hct1Meta with ⟨_, hct1_le, hct1_63, hct1_ne, hct1Buf_bnd⟩
  have hct1BufUnpack : (if ct1Cap = 0 then AtomSep.emp else ptsTo ct1Buf .full ct1 ∗
      if Dfrac.full = Dfrac.full then
        ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ∗ m.Block ct1Buf ct1Cap
      else AtomSep.emp) ⊢
      ptsTo ct1Buf .full ct1 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ∗ m.Block ct1Buf ct1Cap := by
    rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
  ipm have [hct1Pts, hct1Uninit, hct1Blk] consuming hct1BufOwn by hct1BufUnpack
  -- Normalize a1+56, a1+64, a1+80, a1+88
  have ha1_56 : ptsToU64 (a1 + 48#64 + 8#64) .full dkBuf ⊢ ptsToU64 (a1 + 56#64) .full dkBuf := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have ha1_64 : ptsToU64 (a1 + 48#64 + 16#64) .full (BitVec.ofNat 64 dk.length) ⊢ ptsToU64 (a1 + 64#64) .full 2400#64 := by
    rw [BitVec.add_assoc, hdk_len]; exact Entails.rfl
  have ha1_80 : ptsToU64 (a1 + 72#64 + 8#64) .full ct1Buf ⊢ ptsToU64 (a1 + 80#64) .full ct1Buf := by
    rw [BitVec.add_assoc]; exact Entails.rfl
  have ha1_88 : ptsToU64 (a1 + 72#64 + 16#64) .full (BitVec.ofNat 64 ct1.length) ⊢ ptsToU64 (a1 + 88#64) .full 960#64 := by
    rw [BitVec.add_assoc, hct1_len]; exact Entails.rfl
  ipm have hdkBufU64 consuming hdkBufU64 by ha1_56
  ipm have hdkLenU64 consuming hdkLenU64 by ha1_64
  ipm have hct1BufU64 consuming hct1BufU64 by ha1_80
  ipm have hct1LenU64 consuming hct1LenU64 by ha1_88
  -- Split stack slots ab 0 + 16 (24 + 8) and ab 0 + 496 (672 + 16 + 16 + 16 + 16 + 8 + 1160)
  ipm have [hu16_24, hu40_8] consuming hu16 by
    uninit_split_at (ab 0) (a := 16) (b := 40) (m1 := 24) (m2 := 8) rfl rfl (by omega)
  have hu496_split : ptsToUninit (ab 0 + 496#64) 1904 ⊢
      ptsToUninit (ab 0 + 496#64) 672 ∗
      ptsToUninit (ab 0 + 1168#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 16 ∗
      ptsToUninit (ab 0 + 1200#64) 16 ∗ ptsToUninit (ab 0 + 1216#64) 16 ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 1160 := by
    rw [show (1904 : Nat) = 672 + (16 + (16 + (16 + (16 + (8 + 1160))))) by rfl]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc]; exact Entails.rfl
  ipm have [hu496_672, hu1168, hu1184, hu1200, hu1216, hu1232, hu1240] consuming hu496 by hu496_split
  -- Unpack AuthenticatorOwn (48B) at a1 -> 3x16B, and merge ct1 cap+buf at a1+72 -> 16B
  ipm have exists authBs, exists authH, [pure hauthBs_rec, hauthPts, hauthH] consuming hauthOwn by
    LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_authenticatorOwn m.Block auth0 a1 (by bv_omega)
  rcases hauthBs_rec with ⟨hauthBs_len, hauthBs_repack⟩
  ipm have [ha0_16, ha16_16, ha32_16] consuming hauthPts by ptsTo_48_split a1 hauthBs_len
  have hct1_16_join : ptsToU64 (a1 + 72#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (a1 + 80#64) .full ct1Buf ⊢
      ptsTo (a1 + 72#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) := by
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 (BitVec.ofNat 64 ct1Cap)).length = 8 by simp [leBytes64], BitVec.add_assoc]
    exact Entails.rfl
  ipm have hct1Hdr16 consuming [hct1CapU64, hct1BufU64] by hct1_16_join
  -- Split 128B SIMD copy decBuf -> ct2Buf
  have hdecTake128_len : (decoded.take 128).length = 128 := by rw [List.length_take, hdec160]; omega
  ipm have [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7] consuming hdecCt2Pts by ptsTo_128_split decBuf hdecTake128_len
  ipm have [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7] consuming huCt2 by ptsToUninit_128_split ct2Buf
  v5_ipm_do (prog_enter; prog_steps_block)
  -- Re-join ct2Buf, AuthenticatorOwn @ ab 0 + 1168, and ct1 cap+buf @ ab 0 + 1216/1224
  have hct2_join :
      ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE (decoded.take 128) 0)) ∗
      ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 16)) ∗
      ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 32)) ∗
      ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 48)) ∗
      ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 64)) ∗
      ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 80)) ∗
      ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 96)) ∗
      ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 112)) ⊢
      ptsTo ct2Buf .full (decoded.take 128) := by
    rw [← ptsTo_128_split ct2Buf hdecTake128_len]; exact Entails.rfl
  have hauth_join :
      ptsTo (ab 0 + 1168#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE authBs 0))) ∗
      ptsTo (ab 0 + 1184#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
      ptsTo (ab 0 + 1200#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE authBs 32))) ⊢
      ptsTo (ab 0 + 1168#64) .full authBs := by
    dsimp only [ProofLib.V4.Val.encodeLE]
    rw [ptsTo_48_split (ab 0 + 1168#64) hauthBs_len]; simp only [BitVec.add_assoc]; exact Entails.rfl
  have hct1_1216_split :
      ptsTo (ab 0 + 1216#64) .full
        (Val.encodeLE ProofLib.V4.MemW.w128
          (Val.decodeLE ProofLib.V4.MemW.w128 (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf))) ⊢
      ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (ab 0 + 1224#64) .full ct1Buf := by
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE]
    rw [leBytes128_word128OfBytesLE_16 (by simp [leBytes64]), ptsTo_append (by simp [leBytes64]),
      show (leBytes64 (BitVec.ofNat 64 ct1Cap)).length = 8 by simp [leBytes64], BitVec.add_assoc]
    exact Entails.rfl
  ipm have hauthStackPts consuming [H11, H111, H1] by hauth_join
  ipm have hauthStack consuming [hauthStackPts, hauthH] by hauthBs_repack (ab 0 + 1168#64) (by bv_omega)
  ipm have [hct1CapS, hct1BufS] consuming H by hct1_1216_split
  -- Split hu1240 (1160B) -> 1240..1248 (8B), 1248..2208 (960B), 2208..2336 (128B), 2336..2400 (64B)
  have hu1240_split : ptsToUninit (ab 0 + 1240#64) 1160 ⊢
      ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 960 ∗
      ptsToUninit (ab 0 + 2208#64) 128 ∗ ptsToUninit (ab 0 + 2336#64) 64 := by
    rw [show (1160 : Nat) = 8 + (960 + (128 + 64)) by rfl]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc]; exact Entails.rfl
  ipm have [hu1240_8, hu1248_960, hu2208_128, hu2336_64] consuming hu1240 by hu1240_split
  have h2208_split : ptsToUninit (ab 0 + 2208#64) 128 ⊢
      ptsToUninit (ab 0 + 2208#64) 16 ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗
      ptsToUninit (ab 0 + 2240#64) 16 ∗ ptsToUninit (ab 0 + 2256#64) 16 ∗
      ptsToUninit (ab 0 + 2272#64) 16 ∗ ptsToUninit (ab 0 + 2288#64) 16 ∗
      ptsToUninit (ab 0 + 2304#64) 16 ∗ ptsToUninit (ab 0 + 2320#64) 16 := by
    rw [ptsToUninit_128_split (ab 0 + 2208#64)]; simp only [BitVec.add_assoc]; exact Entails.rfl
  ipm have [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7] consuming hu2208_128 by h2208_split
  -- B11: store ct1Buf @ ab 0 + 56, memcpy(ab 0 + 1248, ct1Buf, 960), copy 128B ct2Buf -> ab 0 + 2208
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
    (Or.inl ⟨rfl, rfl, .full, ct1, rfl⟩)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ekCc1_write]
  dsimp only [ProofLib.V4.Val.as64, memcpyUninitSpec]
  ipm goal split left [hu1248_960, hct1Pts]
  · ipm frame!
  · ipm intro pure _, [hct1StackPts, hct1Pts, pure _]
    v5_ipm_do prog_steps_block
    -- B12 -> B13
    v5_ipm_do (prog_enter; prog_steps_block)
    have hdk_ne_b : (dkBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hdk_ne
    rw [hdk_ne_b, ite_eq_right (fun h => by cases h)]
    ipm goal apply by ek_panic_b13_ok deps a0 decBuf macBuf ct2Buf dkBuf ct1Buf decCap ct1Cap
      pa4 sa4 ep auth0 dk ct1 decoded dkVec ct1Vec ct2Vec ab (∃ₛ P : SepProp, P)
      hab_mod hab_bnd hmac_bnd hct2_bnd hdk_ne (by omega) hct1_le hct1_63 hct1_ne hct1Buf_bnd
      hroBnd hep_max hrk_len hmk_len hdk_len hct1_len hdec160 hdkv hct1v hct2v hcmp_false hpa4 hsa4
    have h2208_rw : ptsTo (ab 0 + 2208#64) .full (decoded.take 128) =
        (ptsTo (ab 0 + 2208#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 0)) ∗
         ptsTo (ab 0 + 2224#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 16)) ∗
         ptsTo (ab 0 + 2240#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (decoded.take 128) 32))) ∗
         ptsTo (ab 0 + 2256#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (decoded.take 128) 48))) ∗
         ptsTo (ab 0 + 2272#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 64)) ∗
         ptsTo (ab 0 + 2288#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 80)) ∗
         ptsTo (ab 0 + 2304#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 96)) ∗
         ptsTo (ab 0 + 2320#64) .full (leBytes128 (word128OfBytesLE (decoded.take 128) 112))) := by
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
      rw [ptsTo_128_split (ab 0 + 2208#64) hdecTake128_len]
      simp only [BitVec.add_assoc, show (2208#64 + 16#64 : BitVec 64) = 2224#64 by rfl,
        show (2208#64 + 32#64 : BitVec 64) = 2240#64 by rfl, show (2208#64 + 48#64 : BitVec 64) = 2256#64 by rfl,
        show (2208#64 + 64#64 : BitVec 64) = 2272#64 by rfl, show (2208#64 + 80#64 : BitVec 64) = 2288#64 by rfl,
        show (2208#64 + 96#64 : BitVec 64) = 2304#64 by rfl, show (2208#64 + 112#64 : BitVec 64) = 2320#64 by rfl]
    rw [h2208_rw, ptsTo_128_split ct2Buf hdecTake128_len]
    ipm frame!
    ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _

private theorem ek_sent_ct1_panic_lower_start {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (physAvail slotsAvail stackNeed : Nat)
    (hstack : ekSentCt1PanicStackNeed deps ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvCt2PanicSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk
        abortPre physAvail slotsAvail (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) stackNeed) := by
  refine abiCallOk_ctx_pre ?_
  let envCtx := ekPanicEnvCtx deps abortPre
  have hLower := ek_panic_lower hpl hpl_spqr hctx hro deps hp
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
        ⌜x0 = outPtr ∧ x1 = selfPtr ∧ x2 = epoch ∧ x3 = chunkPtr ∧
          BOk (.ekSentCt1Received self) ∧
          (States.recv K (.ekSentCt1Received self) { epoch := epoch, payload := .ct2 chunk }).isPanic = true ∧
          outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
          ekSentCt1PhysNeed deps self ≤ physAvail ∧ ekSentCt1SlotsNeed deps self ≤ slotsAvail⌝ ∗
        ctx ∗ ptsToUninit outPtr 0x1f8 ∗ ChunkedEkSentCt1ReceivedOwn m.Block selfPtr .full self ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail ∗ abortPre
      | _ => ⌜False⌝
    post := fun _ _ => ⌜False⌝
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec)
    (by dsimp only [ekSentCt1RecvCt2PanicSpec, spqrRecvCt2Chunk_hints, ekSentCt1PanicStackNeed,
          ekMaxCalleeStack] at hstack ⊢; exact hstack)
    (fun rb => by
      dsimp only [ekSentCt1RecvCt2PanicSpec, v4Spec, readCallConvArgs, spqrRecvCt2Chunk_cc,
        List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
      ipm enter as [pers hc, pure hp0, hu, hs, hch, hh, ha]
      ipm frame!)
    (fun _ _ => by dsimp only [v4Spec, ekSentCt1RecvCt2PanicSpec]; exact Entails.rfl)
    hLower ?_
  intro args ab habLayout
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v0 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w0 a0; cases w0 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v1 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w1 a1; cases w1 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v2 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w2 a2; cases w2 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v3 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w3 a3; cases w3 <;> try (simp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  dsimp only [v4Spec]
  ipm enter as [[pure hp0, pers hctxH, huOut, hselfOwn, hchunkOwn, hheap, habort], halloca]
  rcases hp0 with ⟨rfl, rfl, rfl, rfl, hbok, hpan, hout_al, hout_bnd, hself_al, hself_bnd, hch_bnd, hpa, hsa⟩
  obtain ⟨s', ch', dec1, decoded, dkVec, ct1Vec, ct2Vec, hs_eq, hep_max, hmsg_eq,
    hrk_len, hmk_len, hdk_len, hct1_len, hdkv, hct1v, hct2v,
    hwf_dec, hpts80, hadd_ok, hdm_ok, hdec160, hcmp_false⟩ :=
    states_recv_panic_cases_of_bok hbok hpan
  cases hs_eq
  injection hmsg_eq with hep_eq hpay_eq
  cases hpay_eq
  subst hep_eq
  have hab_mod := frameChunks_ab0_mod16 habLayout (by decide) (by decide) (by decide)
  have hAllEnt : allocaRes spqrRecvCt2Chunk_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 2400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2400 := by
    dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux, spqrRecvCt2Chunk_l2]
    ipm enter as [pure h, hu, _]; ipm frame!
  ipm have [pure hab_bnd, huAb] consuming halloca by hAllEnt
  ipm have [pure hroBnd, hroScka, hroZero, hroCt] consuming hctxH by ek_panic_rodata_extract hctx
  dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  ipm have [pure _, [pure _, hauthOwn, hdkOwn, hct1Own, hepOwn], hdecOwn] from hyp hselfOwn
  let auth0 : Authenticator := self.uc.auth
  have hauth_cast : AuthenticatorOwn m.Block a1 .full self.uc.auth ⊢
      AuthenticatorOwn m.Block a1 .full auth0 := Entails.rfl
  ipm have hauthOwn consuming hauthOwn by hauth_cast
  dsimp only [wpFnTerm]
  v5_ipm_do (prog_enter; prog_steps_block)
  have hu8_split : ptsToUninit (ab 0 + 8#64) (2400 - 8) ⊢
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 2336 := by
    change ptsToUninit (ab 0 + 8#64) 2392 ⊢ _
    refine Entails.trans (uninit_split_at (ab 0) (a := 8) (b := 16) (m1 := 8) (m2 := 2384) rfl rfl (by omega)) ?_
    refine AtomSep.sepConj_mono Entails.rfl ?_
    refine Entails.trans (uninit_split_at (ab 0) (a := 16) (b := 48) (m1 := 32) (m2 := 2352) rfl rfl (by omega)) ?_
    refine AtomSep.sepConj_mono Entails.rfl (uninit_split_at (ab 0) (a := 48) (b := 64) (m1 := 16) (m2 := 2336) rfl rfl (by omega))
  ipm have [hu8_8, hu16_32, hu48_16, hu64_rest] consuming H1 by hu8_split
  v5_ipm_do prog_steps_block
  rw [bne_self_eq_false, ite_eq_right (fun h => by cases h)]
  have hu72_split : ptsToUninit (ab 0 + 64#64 + 8#64) (2336 - 8) ⊢
      ptsToUninit (ab 0 + 72#64) 400 ∗ ptsToUninit (ab 0 + 472#64) 24 ∗
      ptsToUninit (ab 0 + 496#64) 1904 := by
    rw [BitVec.add_assoc]; change ptsToUninit (ab 0 + 72#64) 2328 ⊢ _
    refine Entails.trans (uninit_split_at (ab 0) (a := 72) (b := 472) (m1 := 400) (m2 := 1928) rfl rfl (by omega)) ?_
    refine AtomSep.sepConj_mono Entails.rfl (uninit_split_at (ab 0) (a := 472) (b := 496) (m1 := 24) (m2 := 1904) rfl rfl (by omega))
  ipm have [hu72_400, hu472_24, hu496_rest] consuming H1 by hu72_split
  v5_ipm_do (prog_enter; prog_steps_block)
  -- B1: memcpy PolyDecoderOwn (a1+104 -> ab 0 + 72, 400B), add_chunk, decoded_message
  ipm have exists decBs, exists decH, [pure hdecBs_rec, hdecPts, hdecH] consuming hdecOwn by
    relocatable_polyDecoderOwn m.Block self.receiving_ct2 (a1 + 104#64) (by bv_omega)
  rcases hdecBs_rec with ⟨hdecBs_len, hdecBs_repack⟩
  -- B1 call 0: memcpy(ab 0 + 72, a1 + 104, 400)
  ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
    (Or.inl ⟨rfl, rfl, .full, decBs, rfl⟩)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ekCc1_write]
  dsimp only [ProofLib.V4.Val.as64, memcpyUninitSpec]
  ipm goal split left [hu72_400, hdecPts]
  · ipm frame!
  · ipm intro pure rv, [hdecDst, hdecSrc, pure _]
    ipm have hdecStack consuming [hdecDst, hdecH] by hdecBs_repack (ab 0 + 72#64) (by bv_omega)
    v5_ipm_do prog_steps_block
    -- B1 call 1: PolyDecoder::add_chunk(ab 0 + 72, a3)
    ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
      (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 72#64, a3, dqChunk, self.receiving_ct2, dec1, chunk, physAvail, slotsAvail, rfl⟩))
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ekCc2_write]
    dsimp only [ProofLib.V4.Val.as64, polyDecoderAddChunkCallSpec]
    ipm goal split left [hdecStack, hchunkOwn, hheap]
    · ipm frame!
      refine ⟨hadd_ok, hwf_dec.1, by bv_omega, by bv_omega, by omega,
        by dsimp only [ekSentCt1PhysNeed] at hpa; omega,
        by dsimp only [ekSentCt1SlotsNeed] at hsa; omega⟩
    · ipm intro hAddPost
      ipm have exists pa1, exists sa1, [pure hAddPure, hdec1Stack, hchunkOwn, hheap1] from hyp hAddPost
      rcases hAddPure with ⟨hpa1, hsa1, hwf_dec1, hpts1⟩
      v5_ipm_do prog_steps_block
      -- B1 call 2: PolyDecoder::decoded_message(ab 0 + 72, sret = ab 0 + 472)
      ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 72#64, ab 0 + 472#64, .full, dec1, some decoded, pa1, sa1, rfl⟩)))
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [ekCc3_write]
      dsimp only [ProofLib.V4.Val.as64, polyDecoderDecodedMsgCallSpec]
      ipm goal split left [hu472_24, hdec1Stack, hheap1]
      · ipm frame!
        refine ⟨hdm_ok, ⟨hwf_dec1, by rw [hpts1]; exact hwf_dec.2⟩,
          by bv_omega, by bv_omega, by bv_omega, by bv_omega,
          by rw [hpts1]; dsimp only [ekSentCt1PhysNeed] at hpa; omega,
          by rw [hpts1]; dsimp only [ekSentCt1SlotsNeed] at hsa; omega⟩
      · ipm intro hDmPost
        ipm have exists pa2, exists sa2, [pure hDmPure, hoptMsg, hdec1Stack, hheap2] from hyp hDmPost
        rcases hDmPure with ⟨hpa2, hsa2⟩
        rw [hpts1] at hpa2 hsa2
        have hoptUnpack : Spqr.Defs.SpqrOptByteVecOwn m.Block (ab 0 + 472#64) .full (some decoded) ⊢
            SpqrByteVecOwn m.Block (ab 0 + 472#64) .full decoded := Entails.rfl
        ipm have hoptMsg consuming hoptMsg by hoptUnpack
        ipm have exists decCap, exists decBuf, [pure hdecMeta, hdecCapU64, hdecBufU64, hdecLenU64, hdecBufOwn] consuming hoptMsg by
          spqrByteVecOwn_eq m.Block (ab 0 + 472#64) .full decoded
        rcases hdecMeta with ⟨hdec_bnd, hdec_le, hdec_63, hdec_ne, hdecBuf_bnd⟩
        have hdecBufUnpack : (if decCap = 0 then AtomSep.emp else ptsTo decBuf .full decoded ∗
            if Dfrac.full = Dfrac.full then
              ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
                m.Block decBuf decCap
            else AtomSep.emp) ⊢
            ptsTo decBuf .full decoded ∗
            ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
            m.Block decBuf decCap := by
          rw [ite_eq_right (fun h => by omega)]; simp only [↓reduceIte]; exact Entails.rfl
        ipm have [hdecPtsBuf, hdecUninitBuf, hdecBlk] consuming hdecBufOwn by hdecBufUnpack
        v5_ipm_do prog_steps_block
        have hnotNone : (BitVec.ofNat 64 decCap + 1#64 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; bv_omega
        rw [hnotNone, ite_eq_right (fun h => by cases h)]
        -- Normalize decVec header addresses (480, 488) and len = 160
        have h480 : ptsToU64 (ab 0 + 472#64 + 8#64) .full decBuf ⊢ ptsToU64 (ab 0 + 480#64) .full decBuf := by
          rw [BitVec.add_assoc]; exact Entails.rfl
        have h488 : ptsToU64 (ab 0 + 472#64 + 16#64) .full (BitVec.ofNat 64 decoded.length) ⊢
            ptsToU64 (ab 0 + 488#64) .full 160#64 := by
          rw [BitVec.add_assoc, hdec160]; exact Entails.rfl
        ipm have hdecBufU64 consuming hdecBufU64 by h480
        ipm have hdecLenU64 consuming hdecLenU64 by h488
        v5_ipm_do (prog_enter; prog_steps_block)
        -- B3 -> B7 -> B8
        v5_ipm_do (prog_enter; prog_steps_block)
        -- B8: shim + alloc(32, 1) for mac
        v5_ipm_do prog_enter
        ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, rustNoAllocShimSpec]
        ipm goal split left []
        · ipm goal assumption
        · ipm intro _
          v5_ipm_do prog_steps_block
          ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa2, sa2, rfl⟩)))))
          dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [ekCc6_write]
          dsimp only [ProofLib.V4.Val.as64, rdlAllocSpec]
          ipm goal split left [hheap2]
          · ipm frame!
            have hmc32p : mallocPhysCost 32 ≤ maxUpTo mallocPhysCost 32 := le_maxUpTo mallocPhysCost (by omega)
            have hmc32s : mallocSlotsCost 32 ≤ maxUpTo mallocSlotsCost 32 := le_maxUpTo mallocSlotsCost (by omega)
            refine ⟨by decide,
              by dsimp only [ekSentCt1PhysNeed] at hpa; omega,
              by dsimp only [ekSentCt1SlotsNeed] at hsa; omega⟩
          · ipm intro pure macBuf, [pure hMacMeta, huMac32, hMacBlk, hheap3]
            rcases hMacMeta with ⟨hmac_ne, hmac_al, hmac_va, hmac_bnd⟩
            v5_ipm_do prog_steps_block
            have hmac_ne_b : (macBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hmac_ne
            rw [hmac_ne_b, ite_eq_right (fun h => by cases h)]
            -- B9: store macBuf @ ab 0 + 48, memcpy(macBuf, decBuf + 128, 32), shim, alloc(128, 1) for ct2
            v5_ipm_do (prog_enter; prog_steps_block)
            have hdecSplit : ptsTo decBuf .full decoded ⊢
                ptsTo decBuf .full (decoded.take 128) ∗ ptsTo (decBuf + 128#64) .full (decoded.drop 128) := by
              conv_lhs => rw [← List.take_append_drop 128 decoded]
              rw [ptsTo_append (by rw [List.length_take, List.length_drop, hdec160]; omega),
                show (decoded.take 128).length = 128 by rw [List.length_take, hdec160]; omega]
              exact Entails.rfl
            ipm have [hdecCt2Pts, hdecMacPts] consuming hdecPtsBuf by hdecSplit
            ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
              (Or.inl ⟨rfl, rfl, .full, decoded.drop 128, rfl⟩)
            dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            rw [ekCc1_write]
            dsimp only [ProofLib.V4.Val.as64, memcpyUninitSpec]
            ipm goal split left [huMac32, hdecMacPts]
            · ipm frame!
              refine ⟨by omega, by bv_omega, by bv_omega⟩
            · ipm intro pure _, [hMacPts, hdecMacPts, pure _]
              ipm goal apply by wpOps_v4Abi0_wand (envCtx := ekPanicEnvCtx deps abortPre)
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
              dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, rustNoAllocShimSpec]
              ipm goal split left []
              · ipm goal assumption
              · ipm intro _
                v5_ipm_do prog_steps_block
                ipm goal apply by wpOps_v4Abi1_wand (envCtx := ekPanicEnvCtx deps abortPre)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa2 - mallocPhysCost 32, sa2 - mallocSlotsCost 32, rfl⟩)))))
                dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                rw [ekCc6_write]
                dsimp only [ProofLib.V4.Val.as64, rdlAllocSpec]
                ipm goal split left [hheap3]
                · ipm frame!
                  have hmc32p : mallocPhysCost 32 ≤ maxUpTo mallocPhysCost 32 := le_maxUpTo mallocPhysCost (by omega)
                  have hmc32s : mallocSlotsCost 32 ≤ maxUpTo mallocSlotsCost 32 := le_maxUpTo mallocSlotsCost (by omega)
                  refine ⟨by decide,
                    by dsimp only [ekSentCt1PhysNeed] at hpa; omega,
                    by dsimp only [ekSentCt1SlotsNeed] at hsa; omega⟩
                · ipm intro pure ct2Buf, [pure hCt2Meta, huCt2_128, hCt2Blk, hheap4]
                  rcases hCt2Meta with ⟨hct2_ne, hct2_al, hct2_va, hct2_bnd⟩
                  v5_ipm_do prog_steps_block
                  have hct2_ne_b : (ct2Buf == 0#64) = false := beq_eq_false_iff_ne.mpr hct2_ne
                  rw [hct2_ne_b, ite_eq_right (fun h => by cases h)]
                  -- B10..B78 via ek_panic_b10_ok
                  have h56_norm : ptsToUninit (ab 0 + 48#64 + 8#64) (16 - 8) ⊢
                      ptsToUninit (ab 0 + 56#64) 8 := by
                    rw [BitVec.add_assoc]; exact Entails.rfl
                  ipm ctx rename H1 to h48_p
                  ipm have hu56 consuming H1 by h56_norm
                  have hmc32p : mallocPhysCost 32 ≤ maxUpTo mallocPhysCost 32 := le_maxUpTo mallocPhysCost (by omega)
                  have hmc32s : mallocSlotsCost 32 ≤ maxUpTo mallocSlotsCost 32 := le_maxUpTo mallocSlotsCost (by omega)
                  ipm goal apply by ek_panic_b10_ok deps a0 a1 decBuf macBuf ct2Buf decCap
                    (pa2 - mallocPhysCost 32 - mallocPhysCost 128)
                    (sa2 - mallocSlotsCost 32 - mallocSlotsCost 128)
                    self.uc.epoch auth0 self.uc.dk self.uc.ct1 decoded dkVec ct1Vec ct2Vec ab
                    (∃ₛ P : SepProp, P) hab_mod hab_bnd hself_al hself_bnd (by omega) (by exact hmac_bnd)
                    (by exact hct2_bnd) hroBnd hep_max hrk_len hmk_len hdk_len hct1_len hdec160
                    hdkv hct1v hct2v hcmp_false
                    (by dsimp only [ekSentCt1PhysNeed, auth0] at hpa ⊢; omega)
                    (by dsimp only [ekSentCt1SlotsNeed, auth0] at hsa ⊢; omega)
                  ipm have hroS from hyp H3
                  ipm have hroZ from hyp H2
                  ipm have hroC from hyp H21
                  have h128_u : ptsToUninit ct2Buf (128#64).toNat ⊢ ptsToUninit ct2Buf 128 := Entails.rfl
                  have h128_h : m.Heap (pa2 - mallocPhysCost 32 - mallocPhysCost (128#64).toNat)
                      (sa2 - mallocSlotsCost 32 - mallocSlotsCost (128#64).toNat) ⊢
                      m.Heap (pa2 - mallocPhysCost 32 - mallocPhysCost 128)
                      (sa2 - mallocSlotsCost 32 - mallocSlotsCost 128) := Entails.rfl
                  ipm have huCt2_128 consuming huCt2_128 by h128_u
                  ipm have hheap4 consuming hheap4 by h128_h
                  ipm frame [hroS, hroZ, hroC, H151, H111, hu16_32, h48_p, hu56, H17, hu496_rest,
                    hauthOwn, hdkOwn, hct1Own, hepOwn, hdecCt2Pts, huCt2_128, hMacPts, hheap4, habort]
                  ipm frame!
                  ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _

set_option maxHeartbeats 2000000 in
/-- Location-aware `AbiCallOk` panic contract for `ekSentCt1RecvRecvCt2ChunkAtom`. -/
theorem ek_sent_ct1_recv_ct2_panic_loc_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (physAvail slotsAvail stackNeed : Nat)
    (hstack : ekSentCt1PanicStackNeed deps ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx (ekSentCt1RecvCt2PanicSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk abortPre physAvail slotsAvail (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) stackNeed) :=
  ek_sent_ct1_panic_lower_start hpl hpl_spqr hctx hro deps hp outPtr selfPtr chunkPtr dqChunk self epoch chunk physAvail slotsAvail stackNeed hstack

/-! ## 3. `statesRecvCt1AckBytePanicSpec` & `states_recv_panic_ct1AckByte_loc_ok` -/

/-- Stack requirement of `States::recv` on its reachable panic path (`0x10a0` frame + `EkSentCt1`). -/
@[expose] def statesRecvPanicStackNeed {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat := 0x10a0 + ekSentCt1PanicStackNeed deps

/-- AAPCS64 panic contract for `statesRecvAtom` (`States::recv` on `MessageOwnCt1AckByte`). -/
@[expose] def statesRecvCt1AckBytePanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (abortPre : SepProp) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      BOk st ∧ (st.recv K msg).isPanic = true ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x3c0 ∗ StatesOwn block selfPtr .full st ∗
    MessageOwnCt1AckByte msgPtr dqMsg msg ∗ heap physAvail slotsAvail ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames statesRecvCt1AckBytePanicSpec

private def srPanicMemcpyV4 (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜n = BitVec.ofNat 64 srcBs.length ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧
          src.toNat + srcBs.length ≤ 2 ^ 64 ∧ srcBs.length < 2 ^ 64⌝ ∗
        ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 rv] =>
        ⌜rv = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
    | _, _ => ⌜False⌝

private def srPanicEkCt2V4 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (abortPre : SepProp) (physAvail slotsAvail physNeed slotsNeed : Nat) :
    V4CallSpec SepProp where
  cc := 6
  pre := fun args => match args with
    | [.int .w64 outP, .int .w64 selfP, .int .w64 ep, .int .w64 chunkP] =>
        ⌜outP = outPtr ∧ selfP = selfPtr ∧ ep = epoch ∧ chunkP = chunkPtr ∧
          BOk (.ekSentCt1Received self) ∧
          (States.recv K (.ekSentCt1Received self) { epoch := epoch, payload := .ct2 chunk }).isPanic = true ∧
          outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x1f8 ∗ ChunkedEkSentCt1ReceivedOwn block selfPtr .full self ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ heap physAvail slotsAvail ∗ abortPre
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private def srPanicEnvCtx {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (abortPre : SepProp) : Arm64EnvCtx where
  symAddr := fun s =>
    match spqrStatesRecv_hints.dataRefs.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match spqrStatesRecv_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64
  calls := fun sym ccId spec =>
    (sym = 4 ∧ ccId = 3 ∧ ∃ dq srcBs, spec = srPanicMemcpyV4 dq srcBs) ∨
    (sym = 17 ∧ ccId = 6 ∧ ∃ outP selfP chunkP dqChunk self ep chunk pa sa,
      spec = srPanicEkCt2V4 F K m.Heap m.Block
        outP selfP chunkP dqChunk self ep chunk abortPre pa sa
        (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self))
  callsInd := fun _ _ _ => False
  callConvs := spqrStatesRecv_ccTable

/-- Location-aware `AbiCallOk` panic contract for `statesRecvAtom` under `BOk st`. -/
theorem states_recv_panic_ct1AckByte_loc_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (abortPre : SepProp) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (hpl_spqr : CliSpqrPanicPlacement pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (_hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (hpn_ek : ∀ s, st = .ekSentCt1Received s → ekSentCt1PhysNeed deps s ≤ physNeed)
    (hsln_ek : ∀ s, st = .ekSentCt1Received s → ekSentCt1SlotsNeed deps s ≤ slotsNeed)
    (hstack : statesRecvPanicStackNeed deps ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg abortPre physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_ctx_pre ?_
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_ro : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_entry4 : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id + 8#64) .discarded [0x24#8, 0x00#8] := by
    have hb : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes :=
      Entails.trans hjt_ro (AtomSep.ObjLink.roDataAtomLoaded_realizes_bytes statesRecvJtAtom pl (by decide))
    have hsp : statesRecvJtAtom.bytes =
        statesRecvJtAtom.bytes.take 8 ++ ([0x24#8, 0x00#8] ++ statesRecvJtAtom.bytes.drop 10) := by
      decide +kernel
    refine Entails.trans hb ?_
    rw [hsp, ptsTo_append (by decide), ptsTo_append (by decide),
      show (statesRecvJtAtom.bytes.take 8).length = 8 by decide]
    ipm enter as [_, h4, _]; ipm goal exact h4
  have hven : ctx ⊢ AtomVeneersLoaded statesRecvAtom pl := by
    have hmem : statesRecvAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        decide (r.offset ∈ LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement.statesRecvCallOffsets)) = true := by
      decide
    have hemp : AtomSep.emp ⊢ AtomVeneersLoaded statesRecvAtom pl :=
      atomVeneersLoaded_of_relocs fun r hr hk => by
        have h1 := List.all_eq_true.mp hmem r hr
        rcases hk with hk | hk <;> simp [hk] at h1
        · exact hpl.ven_states_recv r.offset h1
        · exact hpl.ven_states_recv r.offset h1
    ipm enter as _; ipm goal apply by hemp; ipm frame!
  let envCtx := srPanicEnvCtx deps abortPre
  have hLower := ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    statesRecvAtom pl ctx spqrStatesRecv_ccTable spqrStatesRecv_cc spqrStatesRecv_hints
    GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1
    envCtx (ekSentCt1PanicStackNeed deps)
    (fun d => if d.sym = 17 then ekSentCt1PanicStackNeed deps else 0)
    (by decide) (by intro l hl; exact hl)
    hcode hven
    GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_atom_ok
    GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_no_tpidr
    (by intro d _; split_ifs <;> omega)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      rcases hCall with ⟨hs4, hcc3, dq, srcBs, rfl⟩ | ⟨hs17, hcc6, outP, selfP, chunkP, dqC, selfV, epV, chV, paV, saV, rfl⟩
      · have hall4 : spqrStatesRecv_hints.callees.all (fun d =>
            !(d.sym == 4) ||
            ((d.target == .sym "memcpy" false) && (d.addend == 0) && (d.ccId == 3) && (d.flavor == .sysv))) = true := by decide
        have h1 := List.all_eq_true.mp hall4 desc hMem
        simp only [hs4, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1 with ⟨⟨⟨htgt, hadd⟩, hcc⟩, hflvB⟩
        have hflv : desc.flavor = .sysv := by
          cases hf : desc.flavor
          · rfl
          · rw [hf] at hflvB; cases hflvB
          · rw [hf] at hflvB; cases hflvB
        simp only [htgt, hadd, hs4, hcc, hflv] at hCc hSig ⊢
        have hcc3_lk : spqrStatesRecv_ccTable.lookup 3 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false) := by decide
        rw [hcc3_lk] at hCc; injection hCc with hccEq; subst hccEq
        have hsig3_lk : ProofLib.Arm64.V4.callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false) 0 .sysv =
            some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) := rfl
        simp only [show (4 = 17) = False by decide, ↓reduceIte] at hSig
        rw [hsig3_lk] at hSig; injection hSig with hsigEq; subst hsigEq
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        refine fnSpecAt_of_abiCallOk_conseq (abi := memcpyUninitSpec dq srcBs)
          (Nat.le_refl _) ?_ ?_ (deps.memcpy_ok dq srcBs)
        · intro rb
          have h3 : List.take 3 (List.finRange 8) = [0, 1, 2] := by decide
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs,
            AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
          rw [h3]
          dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
            ProofLib.Arm64.V4.abiValToValExact, srPanicMemcpyV4, memcpyUninitSpec]
          ipm enter as [pure hp, hu, hs]
          rcases hp with ⟨hn, hdst, hsrc, hlt⟩
          have hx2 : rb.x2.toNat = srcBs.length := by
            rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rw [hx2]
          ipm frame!
        · intro rb rb' _
          have h3 : List.take 3 (List.finRange 8) = [0, 1, 2] := by decide
          have h1 : List.take 1 (List.finRange 8) = [0] := by decide
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs,
            AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
          rw [h3, h1]
          dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, ProofLib.Arm64.V4.abiValToValExact,
            srPanicMemcpyV4, memcpyUninitSpec]
          ipm enter as [hd, hs, pure hrv]; ipm frame!
      · have hall17 : spqrStatesRecv_hints.callees.all (fun d =>
            !(d.sym == 17) ||
            ((d.target == .atom ekSentCt1RecvRecvCt2ChunkAtom.id 0) && (d.addend == 0) && (d.ccId == 6) && (d.flavor == .sysv))) = true := by decide
        have h1 := List.all_eq_true.mp hall17 desc hMem
        simp only [hs17, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1 with ⟨⟨⟨htgt, hadd⟩, hcc⟩, hflvB⟩
        have hflv : desc.flavor = .sysv := by
          cases hf : desc.flavor
          · rfl
          · rw [hf] at hflvB; cases hflvB
          · rw [hf] at hflvB; cases hflvB
        simp only [htgt, hadd, hs17, hcc, hflv] at hCc hSig ⊢
        have hcc6_lk : spqrStatesRecv_ccTable.lookup 6 = some (ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false) := by decide
        rw [hcc6_lk] at hCc; injection hCc with hccEq; subst hccEq
        simp only [↓reduceIte] at hSig
        have hsig6_lk : ProofLib.Arm64.V4.callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false)
            (ekSentCt1PanicStackNeed deps) .sysv =
            some (AtomSep.ABI.V2.CallSig.c 4 0 (ekSentCt1PanicStackNeed deps) .sysv) := rfl
        rw [hsig6_lk] at hSig; injection hSig with hsigEq; subst hsigEq
        refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
        refine fnSpecAt_of_abiCallOk_conseq (abi :=
          ekSentCt1RecvCt2PanicSpec F K m.Heap m.Block
            outP selfP chunkP dqC selfV epV chV abortPre paV saV
            (ekSentCt1PhysNeed deps selfV) (ekSentCt1SlotsNeed deps selfV) (ekSentCt1PanicStackNeed deps))
          (Nat.le_refl _) ?_ ?_
          (ek_sent_ct1_recv_ct2_panic_loc_ok hpl hpl_spqr hctx hro deps hp
            outP selfP chunkP dqC selfV epV chV paV saV (ekSentCt1PanicStackNeed deps) (Nat.le_refl _))
        · intro rb
          have h4 : List.take 4 (List.finRange 8) = [0, 1, 2, 3] := by decide
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs,
            AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
          rw [h4]
          dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, ProofLib.Arm64.V4.abiValToValExact,
            srPanicEkCt2V4, ekSentCt1RecvCt2PanicSpec]
          ipm enter as [pure hp, hu, hs, hc, hh, ha]
          ipm frame!
        · intro _ _ _
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, srPanicEkCt2V4, ekSentCt1RecvCt2PanicSpec]
          exact Entails.rfl)
    (hDataRefs := by
      have hall : spqrStatesRecv_hints.dataRefs.all (fun dr =>
          (spqrStatesRecv_hints.dataRefs.find? (fun d => d.sym == dr.sym) == some dr) &&
          (dr.symAddend == 0)) = true := by decide
      intro dr hMem
      have h1 := List.all_eq_true.mp hall dr hMem
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      dsimp only [envCtx, srPanicEnvCtx]
      rw [h1.1, h1.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (hSyms := by
      have hall : spqrStatesRecv_hints.syms.all (fun s =>
          (spqrStatesRecv_hints.dataRefs.find? (fun d => d.sym == s.sym) == none) &&
          (spqrStatesRecv_hints.syms.find? (fun d => d.sym == s.sym) == some s)) = true := by decide
      intro sym hMem
      have h1 := List.all_eq_true.mp hall sym hMem
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      dsimp only [envCtx, srPanicEnvCtx]
      rw [h1.1, h1.2])
    (hTailTop := by
      refine Or.inr (Or.inr ?_)
      have hall : spqrStatesRecv_hints.callees.all (fun d =>
          !(ProofLib.Arm64.V4.arm64CalleeHasJump26 statesRecvAtom d) || (d.sym != 17)) = true := by decide
      intro d hd hjp _
      have h1 := List.all_eq_true.mp hall d hd
      simp [hjp] at h1
      simp [h1])
  let v4Spec : ProofLib.V4.V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [a, b, c, _, _, _, _] => match a, b, c with
        | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
          ⌜x0 = outPtr ∧ x1 = selfPtr ∧ x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            BOk st ∧ (st.recv K msg).isPanic = true ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          ctx ∗ ptsToUninit outPtr 0x3c0 ∗ StatesOwn m.Block selfPtr .full st ∗
          MessageOwnCt1AckByte msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ abortPre
        | _, _, _ => ⌜False⌝
      | _ => ⌜False⌝
    post := fun _ _ => ⌜False⌝
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec)
    (by dsimp only [statesRecvCt1AckBytePanicSpec, spqrStatesRecv_hints, statesRecvPanicStackNeed] at hstack ⊢; omega)
    (fun rb => by
      dsimp only [statesRecvCt1AckBytePanicSpec, v4Spec, readCallConvArgs, spqrStatesRecv_cc,
        List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
      ipm enter as [pers hc, pure hp, hu, hs, hm, hh, ha]
      ipm frame!)
    (fun _ _ => by dsimp only [v4Spec, statesRecvCt1AckBytePanicSpec]; exact Entails.rfl)
    hLower ?_
  intro args ab habLayout
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v0 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w0 a0; cases w0 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v1 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w1 a1; cases w1 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  cases v2 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  rename_i w2 a2; cases w2 <;> try (dsimp only [v4Spec]; ipm enter as [pure hF, _]; exact False.elim hF)
  dsimp only [v4Spec]
  ipm enter as [[pure hp, pers hctxH, huOut, hstOwn, hmsgOwn, hheap, habort], halloca]
  rcases hp with ⟨rfl, rfl, rfl, _, _, _, _, hself_al, hself_bnd, _, _, hmsg_bnd, hbok, hpan, hpn, hsln⟩
  obtain ⟨s, chunk, _, _, _, _, _, hst_eq, _, hmsg_eq, _⟩ := states_recv_panic_cases_of_bok hbok hpan
  have hp_ek : ekSentCt1PhysNeed deps s ≤ physAvail := Nat.le_trans (hpn_ek s hst_eq) hpn
  have hs_ek : ekSentCt1SlotsNeed deps s ≤ slotsAvail := Nat.le_trans (hsln_ek s hst_eq) hsln
  subst hst_eq hmsg_eq
  have hab_mod := frameChunks_ab0_mod16 habLayout (by decide) (by decide) (by decide)
  have hAllEnt : allocaRes GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1.allocas ab ⊢
      ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 := by
    dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux,
      GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1]
    ipm enter as [pure h, hu, _]; ipm frame!
  ipm have [pure hab_bnd, huAb] consuming halloca by hAllEnt
  dsimp only [StatesOwn, MessageOwnCt1AckByte, LibsignalBinary.Proofs.Spqr.Defs.MessageOwn]
  ipm have exists selfTail, [pure hstBnd, htag, hsOwn, hstTail] from hyp hstOwn
  ipm have [pure hmsgBnd2, hmEp, hmPay] from hyp hmsgOwn
  ipm have exists p0, hm1 from hyp hmPay
  ipm have exists p1, [pure hmsgP, hmTag, hmP0, hmChunk, hmP1] from hyp hm1
  ipm have hopen consuming hsOwn by open_chunkedEkSentCt1ReceivedOwn m.Block s (a1 + 8#64)
  ipm have exists bs504, hopen1 from hyp hopen
  ipm have exists H504, [pure hbsP, hbs, hH504] from hyp hopen1
  rcases hbsP with ⟨hbs_len, _, hbs_ep, hrec504⟩
  have hsym0 : envCtx.symAddr 0 = pl.atomAddr statesRecvJtAtom.id := by
    have h1 : envCtx.symAddr 0 = pl.atomAddr statesRecvJtAtom.id + 0#64 + 0#64 := rfl
    rw [h1, BitVec.add_zero, BitVec.add_zero]
  rw [← hsym0] at hjt_entry4
  ipm have hjt4 consuming hctxH by hjt_entry4
  dsimp only [wpFnTerm]
  have hassert_sb0 :
      (match
        ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { })
          (ProofLib.V4.CorePureOp.cmp ProofLib.V4.CmpPred.eq ProofLib.V4.W.w64)
          [ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { })
              (ProofLib.V4.CorePureOp.bin ProofLib.V4.BinOp.add ProofLib.V4.W.w64)
              [Val.int ProofLib.V4.W.w64 (arm64V4Arch.symAddr envCtx 1 + 136#64),
                ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { })
                  (ProofLib.V4.CorePureOp.bin ProofLib.V4.BinOp.shl ProofLib.V4.W.w64)
                  [ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { })
                      (ProofLib.V4.CorePureOp.zext ProofLib.V4.W.w16 ProofLib.V4.W.w64)
                      [Val.decodeLE ProofLib.V4.MemW.w16 [36#8, 0#8]],
                    Val.int ProofLib.V4.W.w64 2#64]],
            Val.int ProofLib.V4.W.w64 (arm64V4Arch.symAddr envCtx 1 + 280#64)] with
      | Val.bool b => b
      | _ => false) = true := by
    simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred,
      ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.argAt, ProofLib.V4.W.bits,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, beq_iff_eq]
    rw [show BitVec.zeroExtend 64 (word16OfBytesLE [36#8, 0#8] 0) <<< ((2#64).toNat % 64) = 144#64 by decide,
      BitVec.add_assoc]; rfl
  v5_ipm_do (prog_enter; prog_steps_block)
  have hself512_len : (leBytes64 6#64 ++ bs504).length = 512 := by simp [hbs_len]
  have hself512_join : ptsToU64 a1 Dfrac.full 6#64 ∗ ptsTo (a1 + 8#64) Dfrac.full bs504 ⊢
      ptsTo a1 Dfrac.full (leBytes64 6#64 ++ bs504) := by
    rw [ptsTo_append (by simp [hbs_len]), show (leBytes64 6#64).length = 8 by decide]
    exact Entails.rfl
  ipm have hself512 consuming [htag, hbs] by hself512_join
  v5_ipm_do (prog_enter; prog_steps_block)
  have hab_split : ptsToUninit (ab 0 + 8#64) (4096 - 8) ⊢
      ptsToUninit (ab 0 + 8#64) 424 ∗
      ptsToUninit (ab 0 + 432#64) 16 ∗
      ptsToUninit (ab 0 + 448#64) 16 ∗
      ptsToUninit (ab 0 + 464#64) 464 ∗
      ptsToUninit (ab 0 + 928#64) 504 ∗
      ptsToUninit (ab 0 + 1432#64) 376 ∗
      ptsToUninit (ab 0 + 1808#64) 504 ∗
      ptsToUninit (ab 0 + 2312#64) 1784 := by
    rw [show (4096 - 8 : Nat) = 424 + (16 + (16 + (464 + (504 + (376 + (504 + 1784)))))) by rfl]
    repeat rw [ptsToUninit_add (by omega)]
    rw [show (ab 0 + 8#64) + BitVec.ofNat 64 424 = ab 0 + 432#64 by bv_omega,
      show (ab 0 + 432#64) + BitVec.ofNat 64 16 = ab 0 + 448#64 by bv_omega,
      show (ab 0 + 448#64) + BitVec.ofNat 64 16 = ab 0 + 464#64 by bv_omega,
      show (ab 0 + 464#64) + BitVec.ofNat 64 464 = ab 0 + 928#64 by bv_omega,
      show (ab 0 + 928#64) + BitVec.ofNat 64 504 = ab 0 + 1432#64 by bv_omega,
      show (ab 0 + 1432#64) + BitVec.ofNat 64 376 = ab 0 + 1808#64 by bv_omega,
      show (ab 0 + 1808#64) + BitVec.ofNat 64 504 = ab 0 + 2312#64 by bv_omega]
    exact Entails.rfl
  ipm have [hu8, hu432, hu448, hu464, hu928, hu1432, hu1808, hu2312] consuming H1 by hab_split
  v5_ipm_do prog_steps_block
  have hdec104 :
      Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 104 (leBytes64 6#64 ++ bs504))) =
        .int .w64 s.uc.epoch := by
    rw [List.drop_append, show List.drop 104 (leBytes64 6#64) = [] by decide, List.nil_append,
      show (leBytes64 6#64).length = 8 by decide, show (104 - 8 : Nat) = 96 by rfl]
    dsimp only [ProofLib.V4.Val.decodeLE]
    congr 1
    rw [← hbs_ep]
    simp [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, List.getD]
  have hule_self : s.uc.epoch.ule s.uc.epoch = true := by simp [BitVec.ule]
  rw [hdec104]
  simp only [↓reduceDIte, hule_self, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.and_false, Bool.not_false, ↓reduceIte]
  rw [show ((0#32 &&& 255#32) == 0#32) = true by decide]
  simp only [↓reduceIte]
  v5_ipm_do (prog_enter; prog_steps_block)
  have hself512_split : ptsTo a1 Dfrac.full (leBytes64 6#64 ++ bs504) ⊢
      ptsToU64 a1 Dfrac.full 6#64 ∗ ptsTo (a1 + 8#64) Dfrac.full bs504 := by
    rw [ptsTo_append (by simp [hbs_len]), show (leBytes64 6#64).length = 8 by decide]
    exact Entails.rfl
  ipm have [htag, hbs] consuming hself512 by hself512_split
  v5_ipm_do (prog_enter; prog_steps_block)
  have hcp_call : envCtx.calls 4 3 (srPanicMemcpyV4 Dfrac.full bs504) :=
    Or.inl ⟨rfl, rfl, Dfrac.full, bs504, rfl⟩
  let sepTop : SepProp := ∃ₛ P : SepProp, P
  v5_ipm_do (v4_call_with hcp_call with
    (ptsToUninit (ab 0 + 928#64) 504 ∗ H504 ∗ ChunkOwn (a2 + 10#64) dqMsg chunk ∗
      abortPre ∗ m.Heap physAvail slotsAvail ∗ sepTop))
  · dsimp only [srPanicMemcpyV4]
    rw [hbs_len]
    ipm frame [hu1808, hbs, hu928, hH504, hmChunk, habort, hheap]
    ipm goal split
    · refine ⟨rfl, ?_, ?_, by omega⟩ <;> (dsimp only [ProofLib.V4.W.bits] at *; bv_omega)
    · ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _
  · intro rets
    rcases rets with _ | ⟨rv, _ | _⟩
    · simp only [srPanicMemcpyV4]; ipm enter as [pure hF, _]; exact False.elim hF
    · cases rv <;> try (simp only [srPanicMemcpyV4]; ipm enter as [pure hF, _]; exact False.elim hF)
      rename_i wrv rvVal; cases wrv <;> try (simp only [srPanicMemcpyV4]; ipm enter as [pure hF, _]; exact False.elim hF)
      dsimp only [srPanicMemcpyV4]
      ipm enter as [[pure hrv, hcpDst, hcpSrc], [hu928, hH504, hmChunk, habort, hheap, htop]]
      subst hrv
      ipm have hsRec consuming [hcpDst, hH504] by hrec504 (ab 0 + 1808#64) (by bv_omega)
      v5_ipm_do prog_steps_block
      have hek_call : envCtx.calls 17 6
          (srPanicEkCt2V4 F K m.Heap m.Block
            (ab 0 + 928#64) (ab 0 + 1808#64) (a2 + 10#64) dqMsg s s.uc.epoch chunk abortPre
            physAvail slotsAvail (ekSentCt1PhysNeed deps s) (ekSentCt1SlotsNeed deps s)) :=
        Or.inr ⟨rfl, rfl, ab 0 + 928#64, ab 0 + 1808#64, a2 + 10#64, dqMsg, s, s.uc.epoch, chunk,
          physAvail, slotsAvail, rfl⟩
      v5_ipm_do (v4_call_with hek_call with sepTop)
      · dsimp only [srPanicEkCt2V4]
        ipm frame [hu928, hsRec, hmChunk, hheap, habort]
        ipm goal split
        · refine ⟨rfl, rfl, rfl, rfl, hbok, hpan, ?_, ?_, ?_, ?_, ?_, hp_ek, hs_ek⟩
          all_goals (dsimp only [ProofLib.V4.W.bits] at *; bv_omega)
        · ipm exit; exact AtomSep.sepExists_intro (Φ := fun P : SepProp => P) _
      · intro rets
        dsimp only [srPanicEkCt2V4]
        ipm enter as [pure hF, _]
        exact False.elim hF
    · simp only [srPanicMemcpyV4]; ipm enter as [pure hF, _]; exact False.elim hF

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2
