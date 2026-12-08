/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` V1 Pure Unfolding, `EpochSecret` Spill, & Result Helpers (`TopApiV1Pure`)

Proves pure `recvV1Post` / `recvV1CoreCost` branch-unfolding and non-panic lemmas,
`OptEpochSecretOwn` spill/repack/dealloc helpers, and `RecvResultOwn` packing helpers in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Pure

open Arm64
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_mono
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_r
)
open AtomSep.Pure (leBytes64_word64OfBytesLE)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch EpochSecret ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State States Message Error Recv
  MsgPreamble PqRatchetStatePB SpqrApiResult SpqrApiError StatesError V1Recv
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  liftStatesResult pbToPqRatchetState chainFrom
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (bytes_split_16)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (OptEpochSecretOwn RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (recvV1CoreCost)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (recvV1Post)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (ofNat64_ne_niche)

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  simpa using (pure_sepConj_intro_left hφ (Entails.rfl (P := P)))

theorem pure_elim_any {φ : Prop} {Q : SepProp} (h : φ → emp ⊢ Q) : ⌜φ⌝ ⊢ Q := by
  simpa using (pure_sepConj_elim_left (φ := φ) (P := emp) (Q := Q) h)

/-! ## 1. Pure `recvV1Post` & `recvV1CoreCost` Unfolding and Non-Panic Lemmas -/

theorem recvV1Post_msgDeser_err (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State} {err : Error}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .error err) :
    recvV1Post F K mp statePb = .error (.err err) := by
  unfold recvV1Post
  simp [hinner, spqrDeps, hdes, Bind.bind, Except.bind]

theorem recvV1Post_fromPb_not_panic (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi}
    (hnp : !(recvV1Post F K mp statePb).isPanic = true)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg) :
    !(States.from_pb spqrPolyApi (spqrAuthApi F) pb).isPanic = true := by
  cases hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | ok _ => rfl
  | error e =>
    cases e with
    | err _ => rfl
    | panic _ =>
      exfalso
      unfold recvV1Post at hnp
      simp [hinner, spqrDeps, hdes, hfp, liftStatesResult, Bind.bind, Except.bind,
        SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp

theorem recvV1Post_fromPb_err (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {err : Error}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err)) :
    recvV1Post F K mp statePb = .error (.err err) := by
  unfold recvV1Post
  simp [hinner, spqrDeps, hdes, hfp, liftStatesResult, Bind.bind, Except.bind]

theorem recvV1Post_statesRecv_not_panic (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    (hnp : !(recvV1Post F K mp statePb).isPanic = true)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0) :
    !(st0.recv K sckaMsg).isPanic = true := by
  cases hsr : st0.recv K sckaMsg with
  | ok _ => rfl
  | error e =>
    cases e with
    | err _ => rfl
    | panic _ =>
      exfalso
      unfold recvV1Post at hnp
      simp [hinner, spqrDeps, hdes, hfp, hsr, liftStatesResult, Bind.bind, Except.bind,
        SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp

theorem recvV1Post_statesRecv_err (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)} {err : Error}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .error (.err err)) :
    recvV1Post F K mp statePb = .error (.err err) := by
  unfold recvV1Post
  simp [hinner, spqrDeps, hdes, hfp, hsr, liftStatesResult, Bind.bind, Except.bind]

theorem recvV1Post_epoch_ne_zero (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (hnp : !(recvV1Post F K mp statePb).isPanic = true)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut) :
    mp.epoch ≠ 0#64 := by
  intro hep
  have hdes0 : Message.deserialize spqrPolyApi 0#64 mp.remaining = .ok sckaMsg := hep ▸ hdes
  unfold recvV1Post at hnp
  simp [hinner, spqrDeps, hep, hdes0, hfp, hsr, liftStatesResult, Bind.bind, Except.bind,
    SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp

theorem recvV1Post_chainFrom_err (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {err : Error}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .error err) :
    recvV1Post F K mp statePb = .error (.err err) := by
  have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
  unfold recvV1Post
  simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, liftStatesResult,
    SpqrApiResult.ofError, Bind.bind, Except.bind]

theorem recvV1Post_addEpoch_ok (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 : Chain} {es : EpochSecret}
    (hnp : !(recvV1Post F K mp statePb).isPanic = true)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hkey : rOut.key = some es) :
    ∃ ch1 : Chain, ch0.addEpoch (spqrHkdfWith F) es = .ok ch1 := by
  cases hae : ch0.addEpoch (spqrHkdfWith F) es with
  | ok ch1 => exact ⟨ch1, rfl⟩
  | error _ =>
    exfalso
    have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
    unfold recvV1Post at hnp
    simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey, hae,
      liftStatesResult, SpqrApiResult.ofError, SpqrApiResult.ofChainPanic,
      Bind.bind, Except.bind, SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp

theorem recvV1Post_recvKey_not_panic (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 ch1 : Chain}
    (hnp : !(recvV1Post F K mp statePb).isPanic = true)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1) :
    !(SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index)).isPanic = true := by
  have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
  cases hrk : SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
  | ok _ => rfl
  | error e =>
    cases e with
    | err _ => rfl
    | panic _ =>
      exfalso
      unfold recvV1Post at hnp
      cases hkey : rOut.key with
      | none =>
        simp [hkey] at hch1; subst hch1
        have hrk' := hrk
        simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey,
          liftStatesResult, SpqrApiResult.ofError, Pure.pure, Except.pure,
          Bind.bind, Except.bind] at hnp
        rw [hrk'] at hnp
        simp [SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp
      | some es =>
        simp [hkey] at hch1
        simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey, hch1,
          liftStatesResult, SpqrApiResult.ofError, SpqrApiResult.ofChainPanic,
          Bind.bind, Except.bind] at hnp
        rw [hrk] at hnp
        simp [SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp

theorem recvV1Post_recvKey_err (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 ch1 : Chain} {err : Error}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1)
    (hrk : SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .error (.err err)) :
    recvV1Post F K mp statePb = .error (.err err) := by
  have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
  unfold recvV1Post
  cases hkey : rOut.key with
  | none =>
    simp [hkey] at hch1; subst hch1
    simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey,
      liftStatesResult, SpqrApiResult.ofError, Pure.pure, Except.pure, Bind.bind, Except.bind]
    rw [hrk]
  | some es =>
    simp [hkey] at hch1
    simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey, hch1,
      liftStatesResult, SpqrApiResult.ofError, SpqrApiResult.ofChainPanic, Bind.bind, Except.bind]
    rw [hrk]

theorem recvV1Post_ok (F : ShaCompress) (K : MlKem)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 ch1 ch2 : Chain}
    {rawKey : List (BitVec 8)}
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1)
    (hrk : SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .ok (ch2, rawKey)) :
    recvV1Post F K mp statePb = .ok {
      state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState {
        inner := some rOut.state.into_pb
        versionNegotiation := none
        chain := some ch2.intoPb
      })
      key := if rawKey.isEmpty then none else some rawKey
    } := by
  have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
  unfold recvV1Post
  cases hkey : rOut.key with
  | none =>
    simp [hkey] at hch1; subst hch1
    simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey,
      liftStatesResult, SpqrApiResult.ofError, Pure.pure, Except.pure, Bind.bind, Except.bind]
    rw [hrk]
  | some es =>
    simp [hkey] at hch1
    simp [hinner, spqrDeps, hdes, hfp, hsr, hep_beq, hcf, hkey, hch1,
      liftStatesResult, SpqrApiResult.ofError, SpqrApiResult.ofChainPanic, Bind.bind, Except.bind]
    rw [hrk]

theorem recvKey_ok_of_ofChainResult_ok
    {r : CryptoVerification.LibsignalSpqrV1.ChainResult (Chain × List (BitVec 8))}
    {ch2 : Chain} {rawKey : List (BitVec 8)}
    (h : SpqrApiResult.ofChainResult r = .ok (ch2, rawKey)) :
    r = .ok (ch2, rawKey) := by
  cases r with
  | ok v =>
    simp [SpqrApiResult.ofChainResult] at h
    exact congrArg Except.ok h
  | error e =>
    cases e <;> simp [SpqrApiResult.ofChainResult] at h

/-! ## 2. `OptEpochSecretOwn` Spill, Repack, & Conditional Dealloc Helpers -/

theorem vecBuf_to_uninit {bufPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full bufPtr bs) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  have hadd : bs.length + (cap - bs.length) = cap := by omega
  rw [← ptsToUninit_add (by omega : bs.length + (cap - bs.length) ≤ 2 ^ 64), hadd]
  exact Entails.rfl

@[expose] def OptEpochResidualOwn (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (q2 : BitVec 128) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some es =>
    ∃ₛ cap : Nat,
      ⌜w0 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        w1 ≠ 0#64 ∧ w1.toNat + cap ≤ 2 ^ 64 ∧
        leBytes128 q2 = leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch⌝ ∗
      (if cap = 0 then emp
       else ptsTo w1 .full es.secret ∗
         ptsToUninit (w1 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block w1 cap)

theorem optEpochSecretOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optEs : Option EpochSecret) :
    OptEpochSecretOwn block ptr .full optEs ⊢
      ∃ₛ (w0 w1 : BitVec 64) (q2 : BitVec 128),
        ⌜w0 = vecNoneNicheWord ↔ optEs = none⌝ ∗
        ptsToU64 ptr .full w0 ∗
        ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsTo (ptr + 16#64) .full (leBytes128 q2) ∗
        OptEpochResidualOwn block w0 w1 q2 optEs := by
  unfold OptEpochSecretOwn OptEpochResidualOwn
  cases optEs with
  | none =>
    simp only []
    apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨_, hp24⟩
    have hsplit : pad =
        leBytes64 (word64OfBytesLE pad 0) ++ leBytes128 (word128OfBytesLE (pad.drop 8) 0) := by
      have hw0 := leBytes64_word64OfBytesLE (xs := pad) (off := 0) (by omega)
      simp only [List.drop_zero] at hw0
      have hd16 := bytes_split_16 (bs := pad.drop 8) (by simp [hp24])
      have hd24 : (pad.drop 8).drop 16 = [] := by simp [hp24]
      rw [hd24, List.append_nil] at hd16
      rw [hw0, ← hd16]
      exact (List.take_append_drop 8 pad).symm
    have ha16 : (ptr + 8#64) + 8#64 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hp_eq : ptsTo (ptr + 8#64) .full pad =
        (ptsToU64 (ptr + 8#64) .full (word64OfBytesLE pad 0) ∗
          ptsTo (ptr + 16#64) .full (leBytes128 (word128OfBytesLE (pad.drop 8) 0))) := by
      conv_lhs => rw [hsplit]
      rw [ptsTo_append (by simp [leBytes64, leBytes128]),
          (by simp [leBytes64] : (leBytes64 (word64OfBytesLE pad 0)).length = 8), ha16]
      rfl
    rw [hp_eq]
    apply Entails.trans _ (sepExists_intro _ vecNoneNicheWord)
    apply Entails.trans _ (sepExists_intro _ (word64OfBytesLE pad 0))
    apply Entails.trans _ (sepExists_intro _ (word128OfBytesLE (pad.drop 8) 0))
    refine pure_sepConj_intro_left ⟨fun _ => trivial, fun _ => rfl⟩ ?_
    simp only [AtomSep.pure_true, AtomSep.sepConj_emp]
    exact Entails.rfl
  | some es =>
    simp only [EpochSecretOwn, SpqrByteVecOwn, ↓reduceIte]
    apply pure_sepConj_elim_left; intro _
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
    let esPure := ptr.toNat + 24 ≤ 2 ^ 64 ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
    let esBuf := if cap = 0 then emp
      else ptsTo bufPtr .full es.secret ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block bufPtr cap)
    refine Entails.trans (by sep_perm :
      ((⌜esPure⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗ esBuf) ∗
       ptsToU64 (ptr + 24#64) .full es.epoch) ⊢
      ⌜esPure⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ptr + 8#64) .full bufPtr ∗
       (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsToU64 (ptr + 24#64) .full es.epoch) ∗ esBuf)) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap, hbnz, hbbnd⟩
    let raw16 := leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch
    let q2 := word128OfBytesLE raw16 0
    have hq2_eq : leBytes128 q2 = raw16 := by
      have h16 := bytes_split_16 (bs := raw16) (by simp [raw16, leBytes64])
      have hd : raw16.drop 16 = [] := by simp [raw16, leBytes64]
      rw [hd, List.append_nil] at h16
      exact h16.symm
    have ha24 : (ptr + 16#64) + 8#64 = ptr + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h16_join :
        (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
          ptsToU64 (ptr + 24#64) .full es.epoch) =
        ptsTo (ptr + 16#64) .full (leBytes128 q2) := by
      rw [hq2_eq]
      change (ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 es.secret.length)) ∗
        ptsTo (ptr + 24#64) .full (leBytes64 es.epoch)) = _
      rw [ptsTo_append (by simp [leBytes64]),
          (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 es.secret.length)).length = 8), ha24]
    rw [h16_join]
    have hw_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche hcap
    apply Entails.trans _ (sepExists_intro _ (BitVec.ofNat 64 cap))
    apply Entails.trans _ (sepExists_intro _ bufPtr)
    apply Entails.trans _ (sepExists_intro _ q2)
    refine pure_sepConj_intro_left ⟨fun h => False.elim (hw_ne h), fun h => nomatch h⟩ ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    apply Entails.trans _ (sepExists_intro _ cap)
    exact pure_intro_left ⟨rfl, hle, hcap, hbnz, hbbnd, hq2_eq⟩

theorem optEpochResidual_repack_some (block : BitVec 64 → Nat → SepProp)
    (dst w0 w1 : BitVec 64) (q2 : BitVec 128) (es : EpochSecret)
    (hdst : dst.toNat + 0x20 ≤ 2 ^ 64) :
    (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
      ptsTo (dst + 16#64) .full (leBytes128 q2) ∗
      OptEpochResidualOwn block w0 w1 q2 (some es)) ⊢
    EpochSecretOwn block dst .full es := by
  unfold OptEpochResidualOwn EpochSecretOwn SpqrByteVecOwn
  simp only [↓reduceIte]
  rw [sepConj_comm (ptsTo _ _ _), sepExists_sepConj_left,
      sepConj_comm (ptsToU64 (dst + 8#64) _ _), sepExists_sepConj_left,
      sepConj_comm (ptsToU64 dst _ _), sepExists_sepConj_left]
  apply sepExists_elim; intro cap
  let epPure := w0 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
    w1 ≠ 0#64 ∧ w1.toNat + cap ≤ 2 ^ 64 ∧
    leBytes128 q2 = leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch
  let epBuf := if cap = 0 then emp
    else ptsTo w1 .full es.secret ∗
      ptsToUninit (w1 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
      block w1 cap
  refine Entails.trans (by sep_perm :
    ((((⌜epPure⌝ ∗ epBuf) ∗ ptsTo (dst + 16#64) .full (leBytes128 q2)) ∗
      ptsToU64 (dst + 8#64) .full w1) ∗ ptsToU64 dst .full w0) ⊢
    ⌜epPure⌝ ∗ (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
      ptsTo (dst + 16#64) .full (leBytes128 q2) ∗ epBuf)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hw0, hle, hcap, hbnz, hbbnd, hq2⟩
  subst hw0
  have ha24 : (dst + 16#64) + 8#64 = dst + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h16_split : ptsTo (dst + 16#64) .full (leBytes128 q2) =
      (ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsToU64 (dst + 24#64) .full es.epoch) := by
    rw [hq2, ptsTo_append (by simp [leBytes64]),
        (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 es.secret.length)).length = 8), ha24]
    rfl
  rw [h16_split]
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full w1 ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗ epBuf) ∗
    ptsToU64 (dst + 24#64) .full es.epoch) ?_
  refine sepConj_mono ?_ Entails.rfl
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ w1)
  exact pure_intro_left ⟨by omega, hle, hcap, hbnz, hbbnd⟩

theorem optEpochResidual_drop_hs (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (q2 : BitVec 128) (optEs : Option EpochSecret)
    (hhs : 2 ^ 64 ≤ (w0 - 1#64).toNat + 2) :
    OptEpochResidualOwn block w0 w1 q2 optEs ⊢ emp := by
  unfold OptEpochResidualOwn
  cases optEs with
  | none =>
    simp only []
    exact pure_elim_any fun _ => Entails.rfl
  | some es =>
    simp only []
    apply sepExists_elim; intro cap
    apply pure_sepConj_elim_left; rintro ⟨hw0, _, hcap, _, _, _⟩
    have hc0 : cap = 0 := by
      subst hw0
      by_cases h : cap = 0
      · exact h
      · exfalso
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hc : (BitVec.ofNat 64 cap).toNat = cap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, hc]; omega), hc, h1]
        omega
    subst hc0
    simp only [↓reduceIte]; exact Entails.rfl

theorem optEpochResidual_prep_dealloc (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (q2 : BitVec 128) (optEs : Option EpochSecret)
    (hlt : (w0 - 1#64).toNat + 2 < 2 ^ 64) :
    OptEpochResidualOwn block w0 w1 q2 optEs ⊢
      |==> ∃ₛ cap : Nat,
        ⌜w0 = BitVec.ofNat 64 cap ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ w1 ≠ 0#64⌝ ∗
        ptsToUninit w1 cap ∗ block w1 cap := by
  unfold OptEpochResidualOwn
  cases optEs with
  | none =>
    simp only []
    apply pure_elim_any; intro hw0; subst hw0
    exfalso
    have hv : (vecNoneNicheWord - 1#64).toNat = 2 ^ 64 - 2 := by decide
    omega
  | some es =>
    simp only []
    apply sepExists_elim; intro cap
    apply pure_sepConj_elim_left; rintro ⟨hw0, hle, hcap, hbnz, hbbnd, _⟩
    have hpos : 1 ≤ cap := by
      subst hw0
      by_cases h : cap = 0
      · subst h
        have hv : (BitVec.ofNat 64 0 - 1#64).toNat = 2 ^ 64 - 1 := by decide
        omega
      · omega
    have hc_nz : cap ≠ 0 := by omega
    simp only [hc_nz, ↓reduceIte]
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (vecBuf_to_uninit hle hbbnd) Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    apply bupd_mono
    apply Entails.trans _ (sepExists_intro _ cap)
    exact pure_intro_left ⟨hw0, hpos, hcap, hbnz⟩

/-! ## 3. `RecvResultOwn` Packing Helpers -/

theorem pack_recvResult_err_full (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (tail16 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x30 ≤ 2 ^ 64) (htail : tail16.length = 16) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) .full err ∗
      ptsTo (sretPtr + 0x20#64) .full tail16) ⊢
    RecvResultOwn block sretPtr .full (.error (.err err)) := by
  unfold RecvResultOwn
  apply Entails.trans _ (sepExists_intro _ tail16)
  exact pure_intro_left ⟨hsret, htail⟩

theorem pack_recvResult_ok_full (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (stateBs : List (BitVec 8)) (optKey : Option (List (BitVec 8)))
    (hsret : sretPtr.toNat + 0x30 ≤ 2 ^ 64) :
    (SpqrByteVecOwn block sretPtr .full stateBs ∗
      SpqrOptByteVecOwn block (sretPtr + 0x18#64) .full optKey) ⊢
    RecvResultOwn block sretPtr .full (.ok { state := stateBs, key := optKey }) := by
  unfold RecvResultOwn
  exact pure_intro_left hsret

end LibsignalBinary.Proofs.Spqr.TopApiV1Pure
