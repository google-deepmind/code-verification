/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure

/-!
# Pure Decomposition & Non-Panic Bridge Lemmas for `spqr::send::<Coins>` (`Cli.SpqrSendPureBridge`)

Connects the binary control flow of `spqr::send::<libsignal_cli_ratchet::Coins>` (`spqrSendCoinsAtom`)
to `CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)`, discharging all
panic branches under `sendPanicsPureB ... = false`, aligning `CoinsState` pointer/tape updates
(`spqrSendTapeAfter`, `spqrSendNextPtrAfter`) across `0`-, `32`-, and `64`-byte draws, and
extracting `SampleNTT` termination/divergence witnesses from `SpqrSendSampleNttTerminates` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendPureBridge

open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Header PolyEncoder Chunk VersionNegotiationPB ChainPB
  Error V1State PqRatchetState
  States V1Send Message
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  spqrDecodeState pqRatchetStateToPb
  decodeState sendAfterStates send sendPanicsPureB sendPanicsB
  expectEncodeBytes bytesToVector?
  MlKem
)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad length_coinsTapePad coinsTapePad_take_eq_coinsDraw_fst
  spqrSendTapeAfter spqrSendTapeAfter_eq_drop_of_rem
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter)
open CryptoVerification.SpqrV1Sync.TopSync (topBytes topPb decodeState_topBytes)
open CryptoVerification.SpqrV1Sync.SendTotal (
  BOk BOkTight EncWF st_bCodec st_encNew st_bSendClosed_tight
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTightW_length_le
)

/-! ## 1. `Coins` Pointer Advancement & `sendPanicsB → sendPanicsPureB` -/

theorem sendPanicsPureB_false_of_sendPanicsB_false {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)}
    (h : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false := by
  unfold sendPanicsB at h
  unfold sendPanicsPureB
  cases hs : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 with
  | ok _ => rfl
  | error e =>
    cases e with
    | err _ => rfl
    | panic _ => rw [hs] at h; cases h

theorem spqrSendNextPtrAfter_of_tape_drop {F : ShaCompress} {K : MlKem}
    {nextPtr : BitVec 64} {stateBs tape : List (BitVec 8)} {k : Nat}
    (htape : spqrSendTapeAfter F K stateBs tape = tape.drop k) :
    spqrSendNextPtrAfter F K nextPtr stateBs tape =
      nextPtr + BitVec.ofNat 64 (min tape.length k) := by
  unfold spqrSendNextPtrAfter
  dsimp only
  rw [htape, List.length_drop]
  have hsub : tape.length - (tape.length - k) = min tape.length k := by omega
  rw [hsub]

@[simp]
theorem spqrSendNextPtrAfter_of_tape_eq {F : ShaCompress} {K : MlKem}
    {nextPtr : BitVec 64} {stateBs tape : List (BitVec 8)}
    (htape : spqrSendTapeAfter F K stateBs tape = tape) :
    spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr := by
  unfold spqrSendNextPtrAfter
  dsimp only
  rw [htape, Nat.sub_self]
  simp

/-! ## 2. `spqrDecodeState` ↔ `decodeState (spqrDeps F K)` & Early Exits -/

theorem decodeState_spqrDeps_eq (F : ShaCompress) (K : MlKem) (bs : List (BitVec 8)) :
    decodeState (spqrDeps F K) bs = pqRatchetStateToPb <$> spqrDecodeState bs := by
  unfold decodeState spqrDecodeState CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
  by_cases hemp : bs.isEmpty = true
  · simp only [hemp, ↓reduceIte]; rfl
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, spqrDeps,
      CryptoVerification.LibsignalSpqrV1.Proto.decodeState]
    cases CryptoVerification.LibsignalSpqrV1.PqRatchetState.decode bs <;> rfl

theorem send_of_decodeState_error (F : ShaCompress) (K : MlKem)
    {stateBs tape : List (BitVec 8)} {e : Error}
    (hdec : spqrDecodeState stateBs = .error e) :
    (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 = .error (.err e) ∧
    spqrSendTapeAfter F K stateBs tape = tape ∧
    ∀ nextPtr, spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr := by
  have hrem : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (.error (.err e), coinsTapePad tape) := by
    unfold send
    rw [decodeState_spqrDeps_eq, hdec]
    rfl
  have htape : spqrSendTapeAfter F K stateBs tape = tape := by
    simpa using spqrSendTapeAfter_eq_drop_of_rem (k := 0) (by omega) (by rw [hrem]; simp)
  exact ⟨by rw [hrem], htape, fun nextPtr => spqrSendNextPtrAfter_of_tape_eq htape⟩

theorem send_of_inner_none (F : ShaCompress) (K : MlKem)
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState}
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hnone : stPb.inner = none) :
    (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      .ok { state := [], msg := [], key := none } ∧
    spqrSendTapeAfter F K stateBs tape = tape ∧
    ∀ nextPtr, spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr := by
  have hrem : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (.ok { state := [], msg := [], key := none }, coinsTapePad tape) := by
    unfold send
    rw [decodeState_spqrDeps_eq, hdec]
    dsimp only [Functor.map, Except.map, pqRatchetStateToPb]
    rw [hnone]; rfl
  have htape : spqrSendTapeAfter F K stateBs tape = tape := by
    simpa using spqrSendTapeAfter_eq_drop_of_rem (k := 0) (by omega) (by rw [hrem]; simp)
  exact ⟨by rw [hrem], htape, fun nextPtr => spqrSendNextPtrAfter_of_tape_eq htape⟩

theorem send_of_statesFromPb_err (F : ShaCompress) (K : MlKem)
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState} {pb : V1State} {e : Error}
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err e)) :
    (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 = .error (.err e) ∧
    spqrSendTapeAfter F K stateBs tape = tape ∧
    ∀ nextPtr, spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr := by
  have hrem : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (.error (.err e), coinsTapePad tape) := by
    unfold send
    rw [decodeState_spqrDeps_eq, hdec]
    dsimp only [Functor.map, Except.map, pqRatchetStateToPb]
    rw [hinner]
    dsimp only [Option.map, spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult]
    rw [hfpb]
  have htape : spqrSendTapeAfter F K stateBs tape = tape := by
    simpa using spqrSendTapeAfter_eq_drop_of_rem (k := 0) (by omega) (by rw [hrem]; simp)
  exact ⟨by rw [hrem], htape, fun nextPtr => spqrSendNextPtrAfter_of_tape_eq htape⟩

theorem not_statesFromPb_panic_of_no_panic {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {stPb : PqRatchetState} {pb : V1State}
    {p : CryptoVerification.LibsignalSpqrV1.StatesPanic}
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 pb))
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false)
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.panic p)) :
    False := by
  have hrem : send (spqrDeps F K) (spqrHkdfWith F) stateBs padded =
      (.error (.panic .v1), padded) := by
    unfold send
    rw [decodeState_spqrDeps_eq, hdec]
    dsimp only [Functor.map, Except.map, pqRatchetStateToPb]
    rw [hinner]
    dsimp only [Option.map, spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult]
    rw [hfpb]
  unfold sendPanicsPureB at hnp
  rw [hrem] at hnp
  cases hnp

/-! ## 3. `States::send` Non-Panic Unpacking & `SampleNTT` Extraction -/

theorem coinsDraw_coinsTapePad_64 (tape : List (BitVec 8)) :
    (coinsDraw (coinsTapePad tape) 64).1 = (coinsDraw tape 64).1 := by
  have hlen : 64 ≤ (coinsTapePad tape).length := by rw [length_coinsTapePad]; omega
  unfold coinsDraw
  dsimp only
  rw [Nat.min_eq_right hlen]
  have h0 : 64 - 64 = 0 := rfl
  rw [h0, List.replicate_zero, List.append_nil]
  exact coinsTapePad_take_eq_coinsDraw_fst tape (Nat.le_refl 64)

theorem sampleNttTerminates_keysUnsampled {F : ShaCompress}
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState} {pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)}
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.keysUnsampled s)) :
    Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ := by
  have h1 := (hterm stPb pb (.keysUnsampled s) hdec hinner hfpb).1 s rfl
  have heq : (⟨(coinsDraw (coinsTapePad tape) 64).1,
      coinsDraw_fst_length (coinsTapePad tape) 64⟩ : List.Vector (BitVec 8) 64) =
      ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ :=
    Subtype.ext (coinsDraw_coinsTapePad_64 tape)
  rwa [heq] at h1

theorem sampleNttTerminates_headerReceived {F : ShaCompress}
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState} {pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.headerReceived s)) :
    Mlkem768Encaps1Terminates s.uc.hdr :=
  (hterm stPb pb (.headerReceived s) hdec hinner hfpb).2 s rfl

private theorem states_send_not_err {F : ShaCompress} {K : MlKem}
    (st0 : States spqrPolyApi (spqrAuthApi F)) (padded : List (BitVec 8)) (e : Error) :
    st0.send K padded ≠ .error (.err e) := by
  intro hst
  cases st0 with
  | keysUnsampled s =>
    unfold States.send at hst
    cases hm : s.send_hdr_chunk K spqrPolyApi padded <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | keysSampled s =>
    unfold States.send at hst
    cases hm : s.send_hdr_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | headerSent s =>
    unfold States.send at hst
    cases hm : s.send_ek_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | ct1Received s =>
    unfold States.send at hst
    cases hm : s.send_ek_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | ekSentCt1Received _ => cases hst
  | noHeaderReceived _ => cases hst
  | headerReceived s =>
    unfold States.send at hst
    cases hm : s.send_ct1_chunk K padded <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | ct1Sampled s =>
    unfold States.send at hst
    cases hm : s.send_ct1_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | ekReceivedCt1Sampled s =>
    unfold States.send at hst
    cases hm : s.send_ct1_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  | ct1Acknowledged _ => cases hst
  | ct2Sampled s =>
    unfold States.send at hst
    cases hm : s.send_ct2_chunk <;>
      simp [hm, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind] at hst

theorem statesSend_ok_of_no_panic {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {stPb : PqRatchetState} {pb : V1State}
    {st0 : States spqrPolyApi (spqrAuthApi F)}
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    ∃ sOut tape',
      st0.send K padded = .ok (sOut, tape') ∧
      send (spqrDeps F K) (spqrHkdfWith F) stateBs padded =
        (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state, tape') := by
  have hin : (pqRatchetStateToPb stPb).inner = some pb := by
    simp [pqRatchetStateToPb, hinner]
  have hfpbD : (spqrDeps F K).statesFromPb pb = .ok st0 := by
    simp [spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult, hfpb]
  cases hst : st0.send K padded with
  | ok pair =>
    rcases pair with ⟨sOut, tape'⟩
    have hD_send : (spqrDeps F K).statesSend st0 padded =
        (.ok (sOut.msg, sOut.key, sOut.state), tape') := by
      simp [spqrDeps, hst]
    refine ⟨sOut, tape', rfl, ?_⟩
    unfold send
    rw [decodeState_spqrDeps_eq, hdec]
    simp only [Functor.map, Except.map, hin, hfpbD, hD_send]
  | error err =>
    cases err with
    | panic p =>
      have hD_send : (spqrDeps F K).statesSend st0 padded = (.error (.panic .v1), padded) := by
        simp [spqrDeps, hst]
      unfold sendPanicsPureB send at hnp
      rw [decodeState_spqrDeps_eq, hdec] at hnp
      simp only [Functor.map, Except.map, hin, hfpbD, hD_send] at hnp
      cases hnp
    | err e =>
      exact absurd hst (states_send_not_err st0 padded e)

theorem bytesToVector?_eq_some_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    bytesToVector? n bs = some ⟨bs, h⟩ := by
  unfold bytesToVector?
  split
  · next h' => exact congrArg some (Subtype.ext rfl)
  · next h' => exact absurd h h'

theorem generate_coinsTapePad_eq (K : MlKem) (tape : List (BitVec 8)) :
    let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    let (hdr, ek, dk) := K.fromSeed seed
    CryptoVerification.LibsignalSpqrV1.generate K (coinsTapePad tape) =
      .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList },
           (coinsTapePad tape).drop 64) := by
  dsimp only
  unfold CryptoVerification.LibsignalSpqrV1.generate
  have htake : (coinsTapePad tape).take 64 = (coinsDraw tape 64).1 :=
    coinsTapePad_take_eq_coinsDraw_fst tape (Nat.le_refl 64)
  have hvec : bytesToVector? 64 ((coinsTapePad tape).take 64) =
      some ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ := by
    rw [htake]
    exact bytesToVector?_eq_some_of_length (coinsDraw_fst_length tape 64)
  change (match bytesToVector? 64 ((coinsTapePad tape).take 64) with
    | none => _
    | some seed => _) = _
  rw [hvec]; rfl

theorem encaps1_coinsTapePad_eq (K : MlKem) (hdr : Header) (tape : List (BitVec 8)) :
    let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
    CryptoVerification.LibsignalSpqrV1.encaps1 K hdr (coinsTapePad tape) =
      match K.encaps1 hdr rand with
      | none => .error .encaps1Failed
      | some (ct1, es, ss) => .ok ((ct1.toList, es.toList, ss.toList), (coinsTapePad tape).drop 32) := by
  dsimp only
  unfold CryptoVerification.LibsignalSpqrV1.encaps1
  have htake : (coinsTapePad tape).take 32 = (coinsDraw tape 32).1 :=
    coinsTapePad_take_eq_coinsDraw_fst tape (by omega)
  have hvec : bytesToVector? 32 ((coinsTapePad tape).take 32) =
      some ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ := by
    rw [htake]
    exact bytesToVector?_eq_some_of_length (coinsDraw_fst_length tape 32)
  change (match bytesToVector? 32 ((coinsTapePad tape).take 32) with
    | none => _
    | some rand => _) = _
  rw [hvec]; rfl

theorem expectEncodeBytes_spqrPolyApi_eq_ok {site : String} {msg : List (BitVec 8)}
    {enc : PolyEncoder}
    (h : expectEncodeBytes spqrPolyApi site msg = .ok enc) :
    PolyEncoder.encodeBytes msg = .ok (.ok enc) := by
  unfold expectEncodeBytes spqrPolyApi at h
  dsimp only at h
  cases he : PolyEncoder.encodeBytes msg with
  | error p => rw [he] at h; cases h
  | ok r =>
    rw [he] at h
    cases r with
    | error _ => cases h
    | ok enc' => injection h with heq; subst heq; rfl

theorem spqrPolyApi_next_chunk_eq_ok {enc enc' : PolyEncoder} {chunk : Chunk}
    (h : spqrPolyApi.next_chunk enc = .ok (enc', chunk)) :
    PolyEncoder.nextChunk enc = .ok (enc', chunk) := by
  unfold spqrPolyApi at h
  dsimp only at h
  cases hc : enc.nextChunk with
  | error p => rw [hc] at h; cases h
  | ok pair => rw [hc] at h; dsimp [Except.mapError] at h; injection h with heq; exact congrArg Except.ok heq

/-! ## 4. `Message.serialize` Non-Empty Version Byte & `sendAfterStates` Non-Panic Lemmas -/

/-- `Message::serialize` ALWAYS begins with `1#8` (`Version.v1.toU8`), so the binary's empty-slice
and bad-version panic branches (`0x2df4` and `0x2e0c`) are unconditionally unreachable. -/
theorem message_serialize_cons_one (msg : Message spqrPolyApi) (index : BitVec 32) :
    ∃ tail : List (BitVec 8), msg.serialize index = 1#8 :: tail := by
  unfold Message.serialize CryptoVerification.LibsignalSpqrV1.encode_chunk
    CryptoVerification.LibsignalSpqrV1.encode_varint
  cases msg.payload <;> (simp only [List.cons_append]; exact ⟨_, rfl⟩)

theorem sendAfterStates_no_panic {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {stPb : PqRatchetState}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {tape' : List (BitVec 8)}
    (heq : send (spqrDeps F K) (spqrHkdfWith F) stateBs padded =
      (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state, tape'))
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p) := by
  intro p hp
  unfold sendPanicsPureB at hnp
  rw [heq, hp] at hnp
  cases hnp

theorem encodeState_spqrDeps_eq (F : ShaCompress) (K : MlKem)
    (v1Pb : V1State) (vn : Option VersionNegotiationPB) (chPb : Option ChainPB) :
    (spqrDeps F K).encodeState { inner := some v1Pb, versionNegotiation := vn, chain := chPb } =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        { inner := some (.v1 v1Pb), versionNegotiation := vn, chain := chPb } :=
  rfl

/-! ## 5. Tight Boundedness (`TopStateTight`, `BOkTight`, `EncWF`) Propagation -/

theorem topStateTight_v1Pb_exists_tight {F : ShaCompress} {K : MlKem}
    {stateBs : List (BitVec 8)} {stPb : PqRatchetState} {v1Pb : V1State}
    (htight : TopStateTight F K stateBs)
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 v1Pb)) :
    ∃ st0, BOkTight (F := F) st0 ∧ v1Pb = st0.into_pb := by
  obtain ⟨w, hw⟩ := htight
  have hlen : (topBytes F K w.st w.vn? w.ch?).length < 2 ^ 64 := by
    rw [← hw.htop.hbytes]
    exact Nat.lt_of_le_of_lt (topStateTightW_length_le F K hw) (by decide)
  have hdt := decodeState_topBytes F K w.st w.vn? w.ch? hlen
  rw [← hw.htop.hbytes, decodeState_spqrDeps_eq, hdec] at hdt
  dsimp only [Functor.map, Except.map] at hdt
  injection hdt with hpb_eq
  have hin := congrArg CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB.inner hpb_eq
  simp only [pqRatchetStateToPb, hinner, Option.map, topPb] at hin
  injection hin with hv1
  exact ⟨w.st, hw.hbok, hv1⟩

theorem topStateTight_st0_tight {F : ShaCompress} {K : MlKem}
    {stateBs : List (BitVec 8)} {stPb : PqRatchetState} {v1Pb : V1State}
    {st0 : States spqrPolyApi (spqrAuthApi F)}
    (htight : TopStateTight F K stateBs)
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0) :
    BOkTight st0 := by
  obtain ⟨st', hbok', rfl⟩ := topStateTight_v1Pb_exists_tight htight hdec hinner
  have hc := st_bCodec F st' hbok'.1
  rw [hfpb] at hc
  injection hc with hc
  subst hc
  exact hbok'

theorem bokTight_after_send {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {stPb : PqRatchetState} {v1Pb : V1State}
    {st0 : States spqrPolyApi (spqrAuthApi F)} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hbok0 : BOkTight st0)
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    ∃ sOut' : V1Send spqrPolyApi (spqrAuthApi F),
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut'.msg sOut'.key sOut'.state ∧
      BOkTight sOut'.state ∧
      (∀ tape', st0.send K padded = .ok (sOut, tape') → sOut = sOut') := by
  obtain ⟨sOut', tape', hst, hsend⟩ := statesSend_ok_of_no_panic (K := K) hdec hinner hfpb hnp
  have hbok' : BOkTight sOut'.state := by
    rcases sOut' with ⟨m, key, st'⟩
    exact st_bSendClosed_tight F K hbok0 hst
  refine ⟨sOut', by rw [hsend], hbok', fun tape1 h1 => ?_⟩
  rw [hst] at h1
  injection h1 with h1
  exact (Prod.mk.inj h1).1.symm

theorem bokTight_after_statesSend {F : ShaCompress} {K : MlKem}
    {st0 : States spqrPolyApi (spqrAuthApi F)} {padded tape' : List (BitVec 8)}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hbok0 : BOkTight st0)
    (hst : st0.send K padded = .ok (sOut, tape')) :
    BOkTight sOut.state := by
  rcases sOut with ⟨m, key, st'⟩
  exact st_bSendClosed_tight F K hbok0 hst

theorem encWF_of_encodeBytes_ok {msg : List (BitVec 8)} {enc : PolyEncoder}
    (henc : PolyEncoder.encodeBytes msg = .ok (.ok enc))
    (heven : msg.length % 2 = 0)
    (hlen : msg.length ≤ 1152) :
    ∃ len, len ≤ 1152 ∧ EncWF len enc := by
  obtain ⟨e, he, hwf⟩ := st_encNew msg heven (by omega)
  rw [henc] at he
  injection he with he
  injection he with he
  subst he
  exact ⟨msg.length, hlen, hwf⟩

theorem bokTight_auth_rootKey_len_headerReceived {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.headerReceived s)) :
    s.uc.auth.rootKey.length = 32 :=
  hbok.1.1.1

theorem bokTight_encWF_keysSampled {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.keysSampled s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_hdr :=
  ⟨96, by decide, hbok.1.2.2⟩

theorem bokTight_encWF_headerSent {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.headerSent s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_ek :=
  ⟨1152, by decide, hbok.1.2.2.1⟩

theorem bokTight_encWF_ct1Received {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.ct1Received s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_ek :=
  ⟨1152, by decide, hbok.1.2.2⟩

theorem bokTight_encWF_ct1Sampled {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.ct1Sampled s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_ct1 :=
  ⟨960, by decide, hbok.1.2.2.1⟩

theorem bokTight_encWF_ekReceivedCt1Sampled {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.ekReceivedCt1Sampled s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_ct1 :=
  ⟨960, by decide, hbok.1.2.2⟩

theorem bokTight_encWF_ct2Sampled {F : ShaCompress}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)}
    (hbok : BOkTight (.ct2Sampled s)) :
    ∃ len, len ≤ 1152 ∧ EncWF len s.sending_ct2 :=
  ⟨160, by decide, hbok.1.2⟩

end LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
