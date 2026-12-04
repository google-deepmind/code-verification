/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr

/-!
# Pure `spqr` Error & `ServiceId` Length Bounds (`Cli.SpqrNoInvalidParams`)

Proves that `CryptoVerification.LibsignalSpqrV1`'s `initialState`, `send`, and `recv` never return
`Error.invalidParams`, discharging the `1 MiB` format-payload upper bound on every reachable
`spqr::Error` arm, and bounds `serviceIdParse` inputs to `≤ 40` bytes (`≤ 1 MiB`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  AuthApi Chain ChainEpochDirection ChainEpochPB ChainPB ChainParamsPB ChainPanic ChainResult
  Direction Epoch EpochDirectionPB EpochSecret Error HkdfFn KeyHistory Message MessageType MlKem
  Params PolyApi PolynomialDecoder PolynomialEncoder PqRatchetStatePB SerializedMessage
  SerializedState SpqrApiDeps SpqrApiError SpqrApiPanic SpqrApiResult States StatesResult
  ToStatesPanic V1State Version VersionNegotiationPB bytesToVector? chainFrom
  chainFromVersionNegotiation decodeState decodeVarintLoop decode_chunk decode_varint
  decoderFromPbStateDecode encoderFromPbStateDecode initInner initialState liftStatesResult
  msgPreamble msg_preamble recv send sendAfterStates spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.LibsignalTripleRatchetRepr (
  hyphenatedLength pniPrefix pniPrefix_word serviceIdParse tryParseHyphenated uuidTryParse
)

/-! ## 1. Error-Exclusion Predicate and `simp` Combinators -/

private def NotInvalidParams : Error → Prop
  | .invalidParams _ => False
  | _ => True
private theorem nip_stateDecode : NotInvalidParams .stateDecode := trivial
private theorem nip_msgDecode : NotInvalidParams .msgDecode := trivial
private theorem nip_macVerifyFailed : NotInvalidParams .macVerifyFailed := trivial
private theorem nip_epochOutOfRange (ep : Epoch) : NotInvalidParams (.epochOutOfRange ep) := trivial
private theorem nip_versionMismatch : NotInvalidParams .versionMismatch := trivial
private theorem nip_minimumVersion : NotInvalidParams .minimumVersion := trivial
private theorem nip_keyJump (c a : BitVec 32) : NotInvalidParams (.keyJump c a) := trivial
private theorem nip_keyTrimmed (a : BitVec 32) : NotInvalidParams (.keyTrimmed a) := trivial
private theorem nip_keyAlreadyRequested (a : BitVec 32) :
    NotInvalidParams (.keyAlreadyRequested a) := trivial
private theorem nip_erroneousDataReceived : NotInvalidParams .erroneousDataReceived := trivial
private theorem nip_sendKeyEpochDecreased (s e : Epoch) :
    NotInvalidParams (.sendKeyEpochDecreased s e) := trivial
private theorem nip_chainNotAvailable : NotInvalidParams .chainNotAvailable := trivial
private def NoInv {ε α : Type} (okE : ε → Prop) (r : Except ε α) : Prop :=
  ∀ e, r = .error e → okE e
private abbrev OkErr {α : Type} (r : Except Error α) : Prop := NoInv NotInvalidParams r
private abbrev OkChain {α : Type} (r : ChainResult α) : Prop :=
  NoInv (fun | .err e => NotInvalidParams e | .panic _ => True) r
private abbrev OkStates {α : Type} (r : StatesResult α) : Prop :=
  NoInv (fun | .err e => NotInvalidParams e | .panic _ => True) r
private abbrev OkApi {α : Type} (r : SpqrApiResult α) : Prop :=
  NoInv (fun | .err e => NotInvalidParams e | .panic _ => True) r
private theorem bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl
private theorem bind_pure {ε α β : Type} (a : α) (f : α → Except ε β) :
    (pure a >>= f) = f a := rfl
private theorem bind_err {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl
private theorem bool_false_eq_true : (false = true) ↔ False := by decide
private theorem bool_true_eq_true : (true = true) ↔ True := by decide
private theorem noInv_ok_iff {ε α : Type} {okE : ε → Prop} (x : α) :
    NoInv okE (.ok x) ↔ True := ⟨fun _ => trivial, fun _ _ h => by cases h⟩
private theorem noInv_pure_iff {ε α : Type} {okE : ε → Prop} (x : α) :
    NoInv okE (pure x) ↔ True := noInv_ok_iff x
private theorem noInv_err_iff {ε α : Type} {okE : ε → Prop} (e : ε) :
    NoInv okE (.error e : Except ε α) ↔ okE e :=
  ⟨fun h => h e rfl, fun he _ h => by injection h with h; subst h; exact he⟩
private theorem noInv_bind_iff {ε α β : Type} {okE : ε → Prop}
    (ma : Except ε α) (f : α → Except ε β) :
    NoInv okE (ma >>= f) ↔ NoInv okE ma ∧ ∀ a, ma = .ok a → NoInv okE (f a) := by
  cases ma with
  | error e => simp [Bind.bind, Except.bind, noInv_err_iff]
  | ok a =>
    simp only [Bind.bind, Except.bind, noInv_ok_iff, true_and]
    exact ⟨fun h a' ha => by injection ha with ha; subst ha; exact h, fun hf => hf a rfl⟩
private theorem noInv_seqRight_iff {ε α β : Type} {okE : ε → Prop}
    (ma : Except ε α) (mb : Except ε β) :
    NoInv okE (ma *> mb) ↔ NoInv okE ma ∧ ∀ a, ma = .ok a → NoInv okE mb := by
  cases ma with
  | error e => simp [SeqRight.seqRight, Except.bind, noInv_err_iff]
  | ok a =>
    simp only [SeqRight.seqRight, Except.bind, noInv_ok_iff, true_and]
    exact ⟨fun h _ _ => h, fun hf => hf a rfl⟩

private theorem noInv_map_iff {ε α β : Type} {okE : ε → Prop} (g : α → β) (r : Except ε α) :
    NoInv okE (g <$> r) ↔ NoInv okE r := by
  cases r <;> simp [Functor.map, Except.map, noInv_ok_iff, noInv_err_iff]
private theorem noInv_ite {ε α : Type} {okE : ε → Prop} (c : Prop) [Decidable c]
    (t e : Except ε α) :
    NoInv okE (if c then t else e) ↔ (c → NoInv okE t) ∧ (¬c → NoInv okE e) := by
  by_cases hc : c <;> simp [hc]
private theorem okChain_ofPanic {α : Type} (r : Except ChainPanic α) :
    OkChain (ChainResult.ofPanic r) := by cases r <;> simp [ChainResult.ofPanic, noInv_ok_iff, noInv_err_iff]
private theorem okChain_ofError_iff {α : Type} (r : Except Error α) :
    OkChain (ChainResult.ofError r) ↔ OkErr r := by
  cases r <;> simp [ChainResult.ofError, noInv_ok_iff, noInv_err_iff]
private theorem okStates_ofPanic {α ε : Type} [ToStatesPanic ε] (r : Except ε α) :
    OkStates (StatesResult.ofPanic r) := by cases r <;> simp [StatesResult.ofPanic, noInv_ok_iff, noInv_err_iff]
private theorem okApi_ofPanic {α : Type} (r : Except SpqrApiPanic α) :
    OkApi (SpqrApiResult.ofPanic r) := by cases r <;> simp [SpqrApiResult.ofPanic, noInv_ok_iff, noInv_err_iff]
private theorem okApi_ofChainPanic {α : Type} (r : Except ChainPanic α) :
    OkApi (SpqrApiResult.ofChainPanic r) := by
  cases r <;> simp [SpqrApiResult.ofChainPanic, noInv_ok_iff, noInv_err_iff]
private theorem okApi_ofError_iff {α : Type} (r : Except Error α) :
    OkApi (SpqrApiResult.ofError r) ↔ OkErr r := by
  cases r <;> simp [SpqrApiResult.ofError, noInv_ok_iff, noInv_err_iff]
private theorem okApi_ofChainResult_iff {α : Type} (r : ChainResult α) :
    OkApi (SpqrApiResult.ofChainResult r) ↔ OkChain r := by
  cases r with
  | ok _ => simp [SpqrApiResult.ofChainResult, noInv_ok_iff]
  | error ce => cases ce <;> simp [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError, noInv_err_iff]
private theorem okApi_liftStatesResult_iff {α : Type} (r : StatesResult α) :
    OkApi (liftStatesResult r) ↔ OkStates r := by
  cases r with
  | ok _ => simp [liftStatesResult, noInv_ok_iff]
  | error se => cases se <;> simp [liftStatesResult, noInv_err_iff]
private theorem not_invalidParams_of_okApi {α : Type} {r : SpqrApiResult α} (hr : OkApi r)
    {msg : String} (h : r = .error (.err (.invalidParams msg))) : False := hr (.err (.invalidParams msg)) h
private theorem okApi_err_elim {α β : Type} {r : SpqrApiResult α} (hr : OkApi r)
    {ae : SpqrApiError} (h : r = .error ae) : OkApi (.error ae : SpqrApiResult β) :=
  (noInv_err_iff ae).mpr (hr ae h)

attribute [local irreducible] NotInvalidParams NoInv

private theorem forall_prod {α β : Type} {P : α × β → Prop} :
    (∀ p : α × β, P p) ↔ ∀ a b, P (a, b) := ⟨fun h a b => h (a, b), fun h ⟨a, b⟩ => h a b⟩
private theorem forall_opt {α : Type} {P : Option α → Prop} :
    (∀ o : Option α, P o) ↔ P none ∧ ∀ a, P (some a) :=
  ⟨fun h => ⟨h none, fun a => h (some a)⟩, fun ⟨hn, hs⟩ => fun | none => hn | some a => hs a⟩
private theorem forall_except {ε α : Type} {P : Except ε α → Prop} :
    (∀ r : Except ε α, P r) ↔ (∀ e, P (.error e)) ∧ ∀ a, P (.ok a) :=
  ⟨fun h => ⟨fun e => h (.error e), fun a => h (.ok a)⟩,
   fun ⟨he, ha⟩ => fun | .error e => he e | .ok a => ha a⟩
private theorem forall_hsRecv {P : PolyApi} {Au : AuthApi}
    {Q : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSentRecvChunk P Au → Prop} :
    (∀ r, Q r) ↔ (∀ s, Q (.stillReceiving s)) ∧ ∀ s, Q (.done s) :=
  ⟨fun h => ⟨fun s => h (.stillReceiving s), fun s => h (.done s)⟩,
   fun ⟨h1, h2⟩ => fun | .stillReceiving s => h1 s | .done s => h2 s⟩
private theorem forall_ekCt1Recv {P : PolyApi} {Au : AuthApi}
    {Q : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1ReceivedRecvChunk P Au → Prop} :
    (∀ r, Q r) ↔ (∀ s, Q (.stillReceiving s)) ∧ ∀ s, Q (.done s) :=
  ⟨fun h => ⟨fun s => h (.stillReceiving s), fun s => h (.done s)⟩,
   fun ⟨h1, h2⟩ => fun | .stillReceiving s => h1 s | .done s => h2 s⟩
private theorem forall_nhRecv {P : PolyApi} {Au : AuthApi}
    {Q : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk P Au → Prop} :
    (∀ r, Q r) ↔ (∀ s, Q (.stillReceiving s)) ∧ ∀ s, Q (.done s) :=
  ⟨fun h => ⟨fun s => h (.stillReceiving s), fun s => h (.done s)⟩,
   fun ⟨h1, h2⟩ => fun | .stillReceiving s => h1 s | .done s => h2 s⟩
private theorem forall_ct1sRecv {P : PolyApi} {Au : AuthApi}
    {Q : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1SampledRecvChunk P Au → Prop} :
    (∀ r, Q r) ↔ (∀ s, Q (.stillReceivingStillSending s)) ∧ (∀ s, Q (.stillReceiving s)) ∧
      (∀ s, Q (.stillSending s)) ∧ ∀ s, Q (.done s) :=
  ⟨fun h => ⟨fun s => h (.stillReceivingStillSending s), fun s => h (.stillReceiving s),
      fun s => h (.stillSending s), fun s => h (.done s)⟩,
   fun ⟨h1, h2, h3, h4⟩ => fun
    | .stillReceivingStillSending s => h1 s | .stillReceiving s => h2 s
    | .stillSending s => h3 s | .done s => h4 s⟩
private theorem forall_ct1aRecv {P : PolyApi} {Au : AuthApi}
    {Q : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1AcknowledgedRecvChunk P Au → Prop} :
    (∀ r, Q r) ↔ (∀ s, Q (.stillReceiving s)) ∧ ∀ s, Q (.done s) :=
  ⟨fun h => ⟨fun s => h (.stillReceiving s), fun s => h (.done s)⟩,
   fun ⟨h1, h2⟩ => fun | .stillReceiving s => h1 s | .done s => h2 s⟩

/-! ## 2. Wire, Chain, and Braid `States` Lemmas -/

section PrivateProofs
set_option linter.unusedSimpArgs false

local macro "simp_noinv" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [bind_ok, bind_pure, bind_err, ite_true, ite_false, bool_false_eq_true,
    bool_true_eq_true, noInv_bind_iff, noInv_seqRight_iff, noInv_map_iff, noInv_ite, noInv_ok_iff,
    noInv_pure_iff, noInv_err_iff, okChain_ofPanic, okChain_ofError_iff, okStates_ofPanic,
    okApi_ofPanic, okApi_ofChainPanic, okApi_ofError_iff, okApi_ofChainResult_iff,
    okApi_liftStatesResult_iff, nip_stateDecode, nip_msgDecode, nip_macVerifyFailed,
    nip_epochOutOfRange, nip_versionMismatch, nip_minimumVersion, nip_keyJump, nip_keyTrimmed,
    nip_keyAlreadyRequested, nip_erroneousDataReceived, nip_sendKeyEpochDecreased,
    nip_chainNotAvailable, forall_prod, forall_opt, forall_except, forall_hsRecv, forall_ekCt1Recv,
    forall_nhRecv, forall_ct1sRecv, forall_ct1aRecv, implies_true, true_implies, false_implies,
    not_true_eq_false, not_false_eq_true, and_self, true_and, and_true, $extra,*])

private theorem okErr_decode_varint (bs : List (BitVec 8)) : OkErr (decode_varint bs) := by
  unfold decode_varint; cases decodeVarintLoop 0 0#64 bs <;> simp_noinv []
private theorem okErr_msgPreamble (msg : SerializedMessage) : OkErr (msgPreamble msg) := by
  cases msg <;> dsimp only [msgPreamble, msg_preamble] <;> simp_noinv [okErr_decode_varint]
private theorem okErr_decode_chunk (P : PolyApi) (s : List (BitVec 8)) :
    OkErr (decode_chunk P s) := by
  unfold decode_chunk; simp_noinv [okErr_decode_varint]
  intro _ rest _ _; cases bytesToVector? 32 (rest.take 32) <;> simp_noinv []
private theorem okErr_msgDeserialize (P : PolyApi) (ep : Epoch) (bs : List (BitVec 8)) :
    OkErr (Message.deserialize P ep bs) := by
  cases bs with
  | nil => dsimp only [Message.deserialize]; simp_noinv []
  | cons b0 rest =>
    dsimp only [Message.deserialize]
    cases MessageType.tryFromU8 b0 with
    | none => simp_noinv []
    | some mt => cases mt <;> dsimp only <;> simp_noinv [okErr_decode_chunk]

private theorem okChain_get (self : KeyHistory) (atIdx currentCtr : BitVec 32)
    (params : ChainParamsPB) : OkChain (self.get atIdx currentCtr params) := by
  have hLoop : ∀ want i, OkChain (self.getLoop atIdx want params i) := by
    intro want i
    suffices ∀ n j, self.data.length - j ≤ n → OkChain (self.getLoop atIdx want params j) from
      this (self.data.length - i) i (Nat.le_refl _)
    intro n; induction n with
    | zero =>
      intro j hj; rw [KeyHistory.getLoop]; split
      · omega
      · simp_noinv []
    | succ n ih =>
      intro j hj; rw [KeyHistory.getLoop]; split
      · split
        · simp_noinv []
        · exact ih (j + KeyHistory.KEY_SIZE) (by unfold KeyHistory.KEY_SIZE; omega)
      · simp_noinv []
  unfold KeyHistory.get; dsimp only; simp_noinv [hLoop]

private theorem okChain_cedKey (hkdf : HkdfFn) (self : ChainEpochDirection)
    (atIdx : BitVec 32) (params : ChainParamsPB) :
    OkChain (self.key hkdf atIdx params) := by
  have hAdv : ∀ s : ChainEpochDirection, OkChain (s.keyAdvanceLoop hkdf atIdx params) := by
    intro s0
    suffices ∀ n (s : ChainEpochDirection), atIdx.toNat - s.ctr.toNat ≤ n →
        OkChain (s.keyAdvanceLoop hkdf atIdx params) from
      this (atIdx.toNat - s0.ctr.toNat) s0 (Nat.le_refl _)
    intro n; induction n with
    | zero =>
      intro s hs; rw [ChainEpochDirection.keyAdvanceLoop]; split
      · omega
      · simp_noinv []
    | succ n ih =>
      intro s hs; rw [ChainEpochDirection.keyAdvanceLoop]; split
      · split
        · simp_noinv []
        · rename_i next' ctr' k hnk
          have := ChainEpochDirection.nextKeyInternal_ctr hkdf s.next next' s.ctr ctr' k hnk
          dsimp only; split
          · simp_noinv []
          · exact ih _ (by dsimp only; omega)
      · simp_noinv []
  unfold ChainEpochDirection.key; dsimp only; simp_noinv [okChain_get, hAdv]

private theorem okErr_epochIdx (self : Chain) (epoch : Epoch) : OkErr (self.epochIdx epoch) := by
  unfold Chain.epochIdx; dsimp only; simp_noinv []
private theorem okChain_sendKey (hkdf : HkdfFn) (self : Chain) (epoch : Epoch) :
    OkChain (self.sendKey hkdf epoch) := by
  unfold Chain.sendKey; dsimp only; simp_noinv [okErr_epochIdx]
  intro _ epochIndex0 _; split <;> simp_noinv []
private theorem okChain_recvKey (hkdf : HkdfFn) (self : Chain) (epoch : Epoch)
    (index : BitVec 32) : OkChain (self.recvKey hkdf epoch index) := by
  unfold Chain.recvKey; simp_noinv [okErr_epochIdx]
  intro _ epochIndex _; cases self.links[epochIndex]? <;> dsimp only <;> simp_noinv [okChain_cedKey]

private theorem okErr_chainFromPb (pb : ChainPB) : OkErr (Chain.fromPb pb) := by
  have hCed : ∀ p, OkErr (ChainEpochDirection.fromPb p) := fun p => by
    unfold ChainEpochDirection.fromPb; simp_noinv []
  have hLinks : ∀ ls, OkErr (Chain.linksFromPb ls) := fun ls => by
    induction ls with
    | nil => dsimp only [Chain.linksFromPb]; simp_noinv []
    | cons l rest ih =>
      rcases l with ⟨s, r⟩; cases s <;> cases r <;> dsimp only [Chain.linksFromPb] <;>
        simp_noinv [hCed, ih]
  rcases pb with ⟨dir, _, ls, _, _, params⟩
  unfold Chain.fromPb; dsimp only
  cases Direction.fromI32? dir <;> cases params <;> dsimp only <;> simp_noinv [hLinks]

private theorem okErr_chainFromVn (hkdf : HkdfFn) (vn : VersionNegotiationPB) :
    OkErr (chainFromVersionNegotiation hkdf vn) := by
  unfold chainFromVersionNegotiation Chain.new; dsimp only
  cases Direction.fromI32? vn.direction <;> cases vn.chainParams <;> dsimp only <;> simp_noinv []
private theorem okErr_chainFrom (hkdf : HkdfFn) (pb : Option ChainPB)
    (vn : Option VersionNegotiationPB) : OkErr (chainFrom hkdf pb vn) := by
  unfold chainFrom; cases pb <;> cases vn <;> dsimp only <;>
    simp_noinv [okErr_chainFromPb, okErr_chainFromVn]

private theorem okStates_encFromPb (P : PolyApi) (pb? : Option PolynomialEncoder) :
    OkStates (encoderFromPbStateDecode P pb?) := by
  unfold encoderFromPbStateDecode; cases pb? <;> dsimp only <;> simp_noinv []
private theorem okStates_decFromPb (P : PolyApi) (pb? : Option PolynomialDecoder) :
    OkStates (decoderFromPbStateDecode P pb?) := by
  unfold decoderFromPbStateDecode; cases pb? <;> dsimp only <;> simp_noinv []

private theorem okStates_uc_ku (Au : AuthApi) (u : V1State.Unchunked.KeysUnsampled) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, h]
private theorem okStates_uc_hs (Au : AuthApi) (u : V1State.Unchunked.HeaderSent) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb, h]
private theorem okStates_uc_eks (Au : AuthApi) (u : V1State.Unchunked.EkSent) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, h]
private theorem okStates_uc_ekct1 (Au : AuthApi) (u : V1State.Unchunked.EkSentCt1Received) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.from_pb, h]
private theorem okStates_uc_nhr (Au : AuthApi) (u : V1State.Unchunked.NoHeaderReceived) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, h]
private theorem okStates_uc_hr (Au : AuthApi) (u : V1State.Unchunked.HeaderReceived) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, h]
private theorem okStates_uc_ct1s (Au : AuthApi) (u : V1State.Unchunked.Ct1Sent) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.from_pb, h]
private theorem okStates_uc_ct1ek (Au : AuthApi) (u : V1State.Unchunked.Ct1SentEkReceived) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb, h]
private theorem okStates_uc_ct2s (Au : AuthApi) (u : V1State.Unchunked.Ct2Sent) :
    OkStates (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb Au u) := by
  cases h : u.auth <;> simp_noinv [CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, h]

private theorem okStates_statesFromPb (P : PolyApi) (Au : AuthApi) (pb : V1State) :
    OkStates (States.from_pb P Au pb) := by
  unfold States.from_pb
  cases pb.innerState with
  | none => simp_noinv []
  | some inner =>
    cases inner <;> dsimp only [
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb]
    · rename_i s; cases s.uc <;> dsimp only <;> simp_noinv [okStates_uc_ku]
    · rename_i s; cases s.uc <;> dsimp only <;> simp_noinv [okStates_uc_hs, okStates_encFromPb]
    · rename_i s; cases s.receivingCt1 <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_eks, okStates_encFromPb, okStates_decFromPb]
    · rename_i s; cases s.uc <;> dsimp only <;> simp_noinv [okStates_uc_ekct1, okStates_encFromPb]
    · rename_i s; cases s.receivingCt2 <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_ekct1, okStates_decFromPb]
    · rename_i s; cases s.receivingHdr <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_nhr, okStates_decFromPb]
    · rename_i s; cases s.receivingEk <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_hr, okStates_decFromPb]
    · rename_i s; cases s.receivingEk <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_ct1s, okStates_encFromPb, okStates_decFromPb]
    · rename_i s; cases s.uc <;> dsimp only <;> simp_noinv [okStates_uc_ct1ek, okStates_encFromPb]
    · rename_i s; cases s.receivingEk <;> cases s.uc <;> dsimp only <;>
        simp_noinv [okStates_uc_ct1s, okStates_decFromPb]
    · rename_i s; cases s.uc <;> dsimp only <;> simp_noinv [okStates_uc_ct2s, okStates_encFromPb]
private theorem okStates_statesSend (K : MlKem) {P : PolyApi} {Au : AuthApi}
    (self : States P Au) (tape : List (BitVec 8)) : OkStates (self.send K tape) := by
  cases self <;> dsimp only [States.send] <;> simp_noinv []
private theorem okStates_statesRecv (K : MlKem) {P : PolyApi} {Au : AuthApi}
    (self : States P Au) (msg : Message P) : OkStates (self.recv K msg) := by
  rcases msg with ⟨ep, payload⟩
  cases self <;> cases payload <;> (try rename_i b; try cases b) <;> dsimp only [States.recv,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.recv_ct2,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.recv_header,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek] <;> simp_noinv []

/-! ## 3. Concrete `spqrDeps` Bridges & Top-Level `initialState`, `send`, `recv` -/

private theorem okApi_deps_statesFromPb (F : ShaCompress) (K : MlKem)
    (pb : (spqrDeps F K).V1StatePB) : OkApi ((spqrDeps F K).statesFromPb pb) :=
  (okApi_liftStatesResult_iff _).mpr (okStates_statesFromPb spqrPolyApi (spqrAuthApi F) pb)
private theorem okApi_deps_statesSend (F : ShaCompress) (K : MlKem)
    (st : (spqrDeps F K).States) (tape : List (BitVec 8)) :
    OkApi ((spqrDeps F K).statesSend st tape).1 := by
  dsimp only [spqrDeps]; have h := okStates_statesSend K st tape
  cases hS : st.send K tape with
  | ok p => rcases p with ⟨_, _⟩; simp_noinv []
  | error se => simp only [hS, noInv_err_iff] at h; cases se <;> simp_noinv [h]
private theorem okApi_deps_statesRecv (F : ShaCompress) (K : MlKem)
    (st : (spqrDeps F K).States) (m : (spqrDeps F K).MessageV1) :
    OkApi ((spqrDeps F K).statesRecv st m) := by
  dsimp only [spqrDeps]; have h := okStates_statesRecv K st m
  cases hR : st.recv K m with
  | ok _ => simp_noinv []
  | error se => simp only [hR, noInv_err_iff] at h; cases se <;> simp_noinv [h]
private theorem okApi_deps_msgDeserialize (F : ShaCompress) (K : MlKem)
    (ep : Epoch) (rem : List (BitVec 8)) :
    OkApi ((spqrDeps F K).msgDeserialize ep rem) := by
  dsimp only [spqrDeps]; have h := okErr_msgDeserialize spqrPolyApi ep rem
  cases hD : Message.deserialize spqrPolyApi ep rem with
  | ok _ => simp_noinv []
  | error e => simp only [hD, noInv_err_iff] at h; simp_noinv [h]

attribute [local irreducible] spqrDeps spqrHkdfWith

private theorem okErr_decodeState (D : SpqrApiDeps) (s : SerializedState) :
    OkErr (decodeState D s) := by
  unfold decodeState; split
  · simp_noinv []
  · cases D.decodeState s <;> simp_noinv []

private theorem okApi_sendAfterStates (D : SpqrApiDeps) (hkdf : HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB)
    (msg : D.MessageV1) (key : Option EpochSecret) (state : D.States) :
    OkApi (sendAfterStates D hkdf statePb msg key state) := by
  rcases statePb with ⟨inner, vn, ch⟩
  unfold sendAfterStates; dsimp only
  cases ch with
  | none =>
    cases vn with
    | none => simp_noinv []
    | some v =>
      cases hSlt : Version.v0.toI32.slt v.minVersion <;> cases key <;> dsimp only <;>
        simp_noinv [hSlt, okErr_chainFromVn, okChain_sendKey, Option.isNone]
      · cases D.msgSerialize msg 0#32 <;> simp_noinv []
      · intro _ _ _ _ idx _ _; cases D.msgSerialize msg idx <;> simp_noinv []
      · intro _ _ _ _ _ _ idx _ _; cases D.msgSerialize msg idx <;> simp_noinv []
  | some pb =>
    cases key <;> dsimp only <;> simp_noinv [okErr_chainFromPb, okChain_sendKey]
    · intro _ _ _ _ idx _ _; cases D.msgSerialize msg idx <;> simp_noinv []
    · intro _ _ _ _ _ _ idx _ _; cases D.msgSerialize msg idx <;> simp_noinv []

private theorem okApi_send_of (D : SpqrApiDeps) (hkdf : HkdfFn)
    (hFrom : ∀ pb, OkApi (D.statesFromPb pb))
    (hSend : ∀ st t, OkApi (D.statesSend st t).1)
    (stBs tape : List (BitVec 8)) :
    OkApi (send D hkdf stBs tape).1 := by
  have hDec := okErr_decodeState D stBs
  unfold send
  cases h1 : decodeState D stBs with
  | error e => dsimp only; simp only [h1, noInv_err_iff] at hDec; simp_noinv [hDec]
  | ok statePb =>
    dsimp only
    cases statePb.inner with
    | none => simp_noinv []
    | some pb =>
      dsimp only; have hF := hFrom pb
      cases h2 : D.statesFromPb pb with
      | error ae => dsimp only; exact okApi_err_elim hF h2
      | ok st0 =>
        have hS := hSend st0 tape
        rcases D with ⟨_, _, _, _, _, _, _, statesSend, _, _, _, _, _⟩
        dsimp only at hS ⊢
        rcases h3 : statesSend st0 tape with ⟨sendRes, tape'⟩
        rw [h3] at hS; dsimp only at hS ⊢
        cases h4 : sendRes with
        | error ae => exact okApi_err_elim hS h4
        | ok triple =>
          rcases triple with ⟨msg, key, st1⟩
          exact okApi_sendAfterStates _ hkdf statePb msg key st1

private theorem okApi_spqrSend (F : ShaCompress) (K : MlKem)
    (stBs tape : List (BitVec 8)) :
    OkApi (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 :=
  okApi_send_of (spqrDeps F K) (spqrHkdfWith F)
    (okApi_deps_statesFromPb F K) (okApi_deps_statesSend F K) stBs tape

private theorem okApi_spqrRecv (F : ShaCompress) (K : MlKem)
    (stBs msgBs : List (BitVec 8)) :
    OkApi (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs) := by
  unfold recv; dsimp only
  simp only [noInv_bind_iff, okApi_ofError_iff, okErr_msgPreamble, okErr_decodeState, true_and]
  rintro msg _ ⟨inner, vn, ch⟩ _
  cases vn with
  | none =>
    cases inner <;> dsimp only <;>
      simp_noinv [okErr_chainFrom, okChain_recvKey, okApi_deps_msgDeserialize,
        okApi_deps_statesFromPb, okApi_deps_statesRecv]
  | some vn =>
    cases inner <;> cases Version.fromU8? msg.version <;>
      dsimp only <;> (try simp only [bind_pure, bind_err]) <;>
      (try cases Direction.fromI32? vn.direction) <;> (try dsimp only) <;>
      simp_noinv [okErr_chainFrom, okChain_recvKey, okApi_deps_msgDeserialize,
        okApi_deps_statesFromPb, okApi_deps_statesRecv]

end PrivateProofs

/-! ## 4. Exported Public Theorems -/

/-- `initialState` never fails with a clean `SpqrApiError.err` (only `.ok` or `.error (.panic _)`). -/
theorem initialState_no_err (D : SpqrApiDeps) (params : Params) (e : Error) :
    initialState D params ≠ .error (.err e) := by
  unfold initialState
  cases params.version with
  | v0 => rintro ⟨⟩
  | v1 => cases initInner D .v1 params.direction params.authKey <;> rintro ⟨⟩

/-- `spqrInitialStateRes` never yields `Error.invalidParams`. -/
theorem spqrInitialState_not_invalidParams (F : ShaCompress) (K : MlKem) (params : Params)
    {err : Error}
    (h : (match initialState (spqrDeps F K) params with
      | .ok st => Except.ok st | .error (.err e) => .error e
      | .error (.panic _) => .error Error.stateDecode) = .error err)
    (msg : String) : err ≠ .invalidParams msg := by
  cases hInit : initialState (spqrDeps F K) params with
  | ok _ => rw [hInit] at h; cases h
  | error ae =>
    cases ae with
    | err e => exact False.elim (initialState_no_err (spqrDeps F K) params e hInit)
    | panic _ => rw [hInit] at h; injection h with hEq; subst hEq; rintro ⟨⟩

/-- Format-payload upper bound (`≤ 1 MiB`) for `initialState` + `.stateDecode` panic fallback. -/
theorem initialStateRes_fmt_bounded (F : ShaCompress) (K : MlKem) (params : Params) {err : Error}
    (h : (match initialState (spqrDeps F K) params with
      | .ok st => Except.ok st | .error (.err e) => .error e
      | .error (.panic _) => .error Error.stateDecode) = .error err) :
    match err with
    | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
    | _ => True := by
  cases err with
  | invalidParams msg => exact False.elim (spqrInitialState_not_invalidParams F K params h msg rfl)
  | _ => trivial

/-- Alias of `initialStateRes_fmt_bounded` matching `spqrInitialStateRes`. -/
theorem spqrInitialStateRes_fmt_bounded (F : ShaCompress) (K : MlKem) (params : Params)
    {err : Error}
    (h : (match initialState (spqrDeps F K) params with
      | .ok st => Except.ok st | .error (.err e) => .error e
      | .error (.panic _) => .error Error.stateDecode) = .error err) :
    match err with
    | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
    | _ => True :=
  initialStateRes_fmt_bounded F K params h

/-- `recv` never yields `Error.invalidParams`. -/
theorem spqrRecv_not_invalidParams (F : ShaCompress) (K : MlKem)
    (stBs msgBs : List (BitVec 8)) {err : Error}
    (h : recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs = .error (.err err))
    (msg : String) : err ≠ .invalidParams msg := by
  rintro rfl; exact not_invalidParams_of_okApi (okApi_spqrRecv F K stBs msgBs) h

/-- Format-payload upper bound (`≤ 1 MiB`) for any clean `Error` returned by `spqr::recv`. -/
theorem spqrRecv_fmt_bounded (F : ShaCompress) (K : MlKem)
    (stBs msgBs : List (BitVec 8)) {err : Error}
    (h : recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs = .error (.err err)) :
    match err with
    | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
    | _ => True := by
  cases err with
  | invalidParams msg => exact False.elim (spqrRecv_not_invalidParams F K stBs msgBs h msg rfl)
  | _ => trivial

/-- `send` never yields `Error.invalidParams`. -/
theorem spqrSend_not_invalidParams (F : ShaCompress) (K : MlKem)
    (stBs tape : List (BitVec 8)) {err : Error}
    (h : (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 = .error (.err err))
    (msg : String) : err ≠ .invalidParams msg := by
  rintro rfl; exact not_invalidParams_of_okApi (okApi_spqrSend F K stBs tape) h

/-- Format-payload upper bound (`≤ 1 MiB`) for any clean `Error` returned by `spqr::send`. -/
theorem spqrSend_fmt_bounded (F : ShaCompress) (K : MlKem)
    (stBs tape : List (BitVec 8)) {err : Error}
    (h : (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 = .error (.err err)) :
    match err with
    | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
    | _ => True := by
  cases err with
  | invalidParams msg => exact False.elim (spqrSend_not_invalidParams F K stBs tape h msg rfl)
  | _ => trivial

/-- Any accepted `ServiceId` string has length at most `40` (`36` for ACI, `4 + 36` for `"PNI:"`). -/
theorem serviceIdParse_length_le_40 {nameBytes : List (BitVec 8)}
    (h : (serviceIdParse uuidTryParse nameBytes).isSome = true) :
    nameBytes.length ≤ 40 := by
  unfold serviceIdParse tryParseHyphenated at h
  have hpni : pniPrefix.length = 4 := by rw [pniPrefix_word]; rfl
  split at h
  · split at h
    · rename_i hlen; simp only [List.length_drop, hpni, hyphenatedLength] at hlen; omega
    · cases h
  · split at h
    · rename_i hlen; simp only [hyphenatedLength] at hlen; omega
    · cases h

/-- Corollary (`≤ 1 MiB`) of `serviceIdParse_length_le_40`. -/
theorem serviceIdParse_length_le_1048576 {nameBytes : List (BitVec 8)}
    (h : (serviceIdParse uuidTryParse nameBytes).isSome = true) :
    nameBytes.length ≤ 1048576 := by
  have h40 := serviceIdParse_length_le_40 h; omega

end LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
