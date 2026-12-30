/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec

/-!
# Shared Base for `DirBridge`: `CliSpecDirReadEquivTotal`, Protobuf Rewrapper & `wkgAdv`

Provides the shared definitions and lemmas used by `DirBridgeHopA`, `DirBridgeHopB`, and
`DirBridge`:
1. `CliSpecDirReadEquivTotal` (total `FsReadEquiv` spec on the 5-clause `CliSpecPqxdh` domain);
2. Constructive protobuf `SessionRecord` extras rewrapper `rewrapSessionRecord` and roundtrip
   `rewrapSessionRecord_encodeRecordUnderExtras`;
3. Black-box `keygen` ↔ legacy CLI wrapper adversary `wkgHandle` / `wkgAdv` and its query-bound
   preservation theorem `wkgAdv_perInstanceBounded`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase

open CryptoVerification.E2E (
  Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded PEParams PreKeyBundleFields
  PreKeyMessageFields RecordExtras bhDecodePreKeyMsgE bhDrvSessionInitPrin? bhExpectedPreKeyMsg
  bhInitRegId bhIsInstQueryWithSpqr bhPartneredInnerBytes bytesField cliGameSpec encPendingKyberX
  encPendingPreKeyX encReceiverChain encSenderChain encStateUnderExtras encodeRecordUnderExtras
  initiateTapeLen kyberKey lenField msgField shortCiphertext u8Vec uint32Field wirePrekey
  wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeVarint encodeKey encodeVarint)
open CryptoVerification.SignalSession (
  CliRun FsReadEquiv Inputs InputsFsValid OutcomeDirReadEquiv PksmRejectedAt PqParty PqSessionMatches
  PqxdhPartyInSpecDomain cliProcessInputs filesOf pqInitInputs pqRecvInputs pqSendInputs
  stdinCapBytes
)
open LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec (
  decodeKey_encodeKey decodeVarint_encodeVarint encodeVarint_ne_nil
)
open OracleComp (
  isQueryBoundP_bind isQueryBoundP_pure isQueryBoundP_query_bind_iff isQueryBoundP_query_iff
)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (GhostState IdentityKey PublicKey ReceiverChain)
open _root_.SignalPqxdh (QueryBudget Setup)

/-! ## 1. Total `FsReadEquiv` specification seam -/

/-- Total `FsReadEquiv` preservation satisfied by `patchRunWithKeygen`, scoped to the exact
6-clause domain of `CliSpecPqxdh` (definitionally matching `KeygenPatchRun.CliPqxdhSpecInputs`). -/
@[expose] def CliSpecDirReadEquivTotal (run₀ : CliRun) (W : PEParams) : Prop :=
  ∀ i₁ i₂ : Inputs,
    (∃ st : PqParty, PqxdhPartyInSpecDomain W st ∧
      ((st.session = none ∧
          ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
            i₁ = pqInitInputs W st b t) ∨
        (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
          m.length < 2 ^ 32 ∧ i₁ = pqSendInputs W st m r) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs W st (wireWhisper :: c) rc) ∨
        (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
          m.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) ∧
          i₁ = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧
          i₁ = pqRecvInputs W st c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧
          i₁ = pqRecvInputs W st (wirePrekey :: body) rc))) →
    InputsFsValid i₂ →
    i₁.argv = i₂.argv →
    i₁.stdin = i₂.stdin →
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                (Arm64.Process.initFsState (cliProcessInputs i₂)) →
    ∃ o₁ o₂,
      run₀ i₁ = some o₁ ∧
      run₀ i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂

/-! ## 2. Protobuf `SessionRecord` extras rewrapper -/

@[expose] def scanSessionFields :
    ℕ → Bytes → Bytes × Bool × Bytes → Option (Bytes × Bool × Bytes)
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, bs@(_ :: _), acc =>
      match decodeKey bs with
      | none => none
      | some ((tag, wt), rest) =>
          let next? : Option Bytes :=
            match wt with
            | .varint => (decodeVarint rest).map Prod.snd
            | .lengthDelimited =>
                match decodeVarint rest with
                | none => none
                | some (len, rest1) =>
                    if rest1.length < len.toNat then none
                    else some (rest1.drop len.toNat)
            | _ => none
          match next? with
          | none => none
          | some rest' =>
              let rawField := bs.take (bs.length - rest'.length)
              let acc' :=
                if tag ≤ 7 then (acc.1 ++ rawField, acc.2.1, acc.2.2)
                else if tag == 9 then (acc.1, true, acc.2.2)
                else if tag ≤ 14 then acc
                else (acc.1, acc.2.1, acc.2.2 ++ rawField)
              scanSessionFields fuel rest' acc'

@[expose] def rewrapSessionRecord (x1 : RecordExtras) (raw : Bytes) : Bytes :=
  match decodeKey raw with
  | some ((1, .lengthDelimited), rest1) =>
      match decodeVarint rest1 with
      | some (len, rest2) =>
          if rest2.length == len.toNat then
            match scanSessionFields rest2.length rest2 ([], false, []) with
            | some (pre, hasPend, suf) =>
                msgField 1 (some (pre ++
                  msgField 9 (if hasPend then some (encPendingPreKeyX x1.pending) else none) ++
                  uint32Field 10 x1.remoteRegistrationId ++
                  uint32Field 11 x1.localRegistrationId ++
                  bytesField 13 x1.aliceBaseKey ++
                  msgField 14 (if hasPend then x1.kyber.map encPendingKyberX else none) ++
                  suf))
            | none => raw
          else raw
      | none => raw
  | _ => raw

private def ScanTo (bs : Bytes) (acc r : Bytes × Bool × Bytes) : Prop :=
  ∀ n, bs.length ≤ n → scanSessionFields n bs acc = some r

private def scanStepAcc (t : ℕ) (f : Bytes) (acc : Bytes × Bool × Bytes) : Bytes × Bool × Bytes :=
  if f.isEmpty then acc
  else if t ≤ 7 then (acc.1 ++ f, acc.2.1, acc.2.2)
  else if t == 9 then (acc.1, true, acc.2.2)
  else if t ≤ 14 then acc
  else (acc.1, acc.2.1, acc.2.2 ++ f)

private theorem scanTo_field_core (t : ℕ) (wt : WireType) (f rest rest0 : Bytes)
    (hf_ne : f ≠ [])
    (hnext :
      (match wt with
      | .varint => (decodeVarint rest0).map Prod.snd
      | .lengthDelimited =>
          match decodeVarint rest0 with
          | none => none
          | some (len, rest1) =>
              if rest1.length < len.toNat then none
              else some (rest1.drop len.toNat)
      | _ => none) = some rest)
    (hkey : decodeKey (f ++ rest) = some ((t, wt), rest0))
    (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (scanStepAcc t f acc) r) :
    ScanTo (f ++ rest) acc r := by
  intro n hn
  have hf_pos : 1 ≤ f.length := List.length_pos_iff.mpr hf_ne
  have hne : f.isEmpty = false := by
    cases f with
    | nil => exact absurd rfl hf_ne
    | cons _ _ => rfl
  cases n with
  | zero =>
      simp only [List.length_append] at hn
      omega
  | succ fuel =>
      cases hbs : f ++ rest with
      | nil => exact absurd (List.append_eq_nil_iff.mp hbs).1 hf_ne
      | cons b tl =>
          have htake : (f ++ rest).take ((f ++ rest).length - rest.length) = f := by simp
          have hfuel : rest.length ≤ fuel := by
            simp only [List.length_append] at hn
            omega
          unfold scanSessionFields
          rw [← hbs, hkey]
          dsimp only
          cases wt with
          | varint | lengthDelimited =>
              dsimp only at hnext ⊢
              rw [hnext]
              dsimp only
              rw [htake]
              simpa [scanStepAcc, hne] using hrest fuel hfuel
          | _ => simp at hnext

private theorem lenField_ne_nil (t : ℕ) (payload : Bytes) : lenField t payload ≠ [] := fun h =>
  encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1

private theorem scanTo_len_field (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (payload rest : Bytes) (hlen : payload.length < 2 ^ 64)
    (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (scanStepAcc t (lenField t payload) acc) r) :
    ScanTo (lenField t payload ++ rest) acc r := by
  refine scanTo_field_core t .lengthDelimited (lenField t payload) rest
    (encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)) (lenField_ne_nil t payload) ?_ ?_ acc r hrest
  · dsimp only
    rw [decodeVarint_encodeVarint _ (payload ++ rest)]
    dsimp only
    have htoNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlen
    rw [htoNat]
    have hnotlt : ¬ ((payload ++ rest).length < payload.length) := by
      rw [List.length_append]
      omega
    simp only [hnotlt, ↓reduceIte, List.drop_left]
  · simp only [lenField, List.append_assoc]
    rw [decodeKey_encodeKey t .lengthDelimited _ h1 h2]

private theorem scanTo_uint32Field (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : BitVec 32) (rest : Bytes) (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (scanStepAcc t (uint32Field t v) acc) r) :
    ScanTo (uint32Field t v ++ rest) acc r := by
  unfold uint32Field at hrest ⊢
  by_cases hv : v = 0
  · simpa [hv, scanStepAcc] using hrest
  · simp only [hv, ↓reduceIte] at hrest ⊢
    refine scanTo_field_core t .varint _ rest (encodeVarint (v.setWidth 64) ++ rest) ?_ ?_ ?_ acc r hrest
    · intro h
      exact encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp h).1
    · rw [decodeVarint_encodeVarint _ rest]
      rfl
    · rw [List.append_assoc, decodeKey_encodeKey t .varint _ h1 h2]

private theorem scanTo_bytesField (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v rest : Bytes) (hlen : v.length < 2 ^ 64) (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (scanStepAcc t (bytesField t v) acc) r) :
    ScanTo (bytesField t v ++ rest) acc r := by
  unfold bytesField at hrest ⊢
  by_cases hv : v = []
  · simpa [hv, scanStepAcc] using hrest
  · simp only [hv, ↓reduceIte] at hrest ⊢
    exact scanTo_len_field t h1 h2 v rest hlen acc r hrest

private theorem scanTo_msgField (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (opt : Option Bytes) (rest : Bytes) (hlen : ∀ b, opt = some b → b.length < 2 ^ 64)
    (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (scanStepAcc t (msgField t opt) acc) r) :
    ScanTo (msgField t opt ++ rest) acc r := by
  cases opt with
  | none => simpa [msgField, scanStepAcc] using hrest
  | some b =>
      simp only [msgField] at hrest ⊢
      exact scanTo_len_field t h1 h2 b rest (hlen b rfl) acc r hrest

private theorem scanTo_receiverChains
    (cs : List ReceiverChain) (rest : Bytes)
    (hlen : (cs.map fun c => lenField 7 (encReceiverChain c)).flatten.length < 2 ^ 64)
    (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest
      (pre ++ (cs.map fun c => lenField 7 (encReceiverChain c)).flatten, pend, suf) r) :
    ScanTo ((cs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest)
      (pre, pend, suf) r := by
  induction cs generalizing pre with
  | nil => simpa using hrest
  | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hlen hrest ⊢
      have hne : (lenField 7 (encReceiverChain c)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (lenField_ne_nil 7 _)
      refine scanTo_len_field 7 (by omega) (by omega) (encReceiverChain c) _
        (by
          simp only [lenField, List.length_append] at hlen
          omega) (pre, pend, suf) r ?_
      simpa [scanStepAcc, hne] using ih
        (by
          simp only [List.length_append] at hlen
          omega) (pre ++ lenField 7 (encReceiverChain c)) (by simpa [List.append_assoc] using hrest)

theorem rewrapSessionRecord_encodeRecordUnderExtras (x0 x1 : RecordExtras)
    (g : GhostState Bytes) (hlen : (encStateUnderExtras x0 g.session).length < 2 ^ 64) :
    rewrapSessionRecord x1 (encodeRecordUnderExtras (fun _ => x0) g) =
      encodeRecordUnderExtras (fun _ => x1) g := by
  set st := g.session
  set s0 := encStateUnderExtras x0 st
  set pre :=
    uint32Field 1 st.sessionVersion ++
    bytesField 2 st.localIdentity.serialize ++
    bytesField 3 ((st.remoteIdentity.map IdentityKey.serialize).getD []) ++
    bytesField 4 (keyToBytes32 st.rootKey) ++
    uint32Field 5 st.previousCounter ++
    msgField 6 (st.senderChain.map encSenderChain) ++
    (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten
  set suf := bytesField 15 st.pqRatchetState
  have hBytesLen : ∀ t (v : Bytes), (bytesField t v).length ≤ s0.length → v.length < 2 ^ 64 := fun t v hle => by
    unfold bytesField at hle
    split_ifs at hle with hv
    · simp [hv]
    · simp only [lenField, List.length_append] at hle
      omega
  have hMsgLen : ∀ t (opt : Option Bytes), (msgField t opt).length ≤ s0.length →
      ∀ b, opt = some b → b.length < 2 ^ 64 := fun t _ hle _ hb => by
    subst hb
    simp only [msgField, lenField, List.length_append] at hle
    omega
  have hAccLow : ∀ t (f : Bytes) (acc : Bytes × Bool × Bytes), t ≤ 7 →
      scanStepAcc t f acc = (acc.1 ++ f, acc.2.1, acc.2.2) := fun t f acc ht => by
    cases f with
    | nil => simp [scanStepAcc]
    | cons _ _ => simp [scanStepAcc, ht]
  have hAccDrop : ∀ t (f : Bytes) (acc : Bytes × Bool × Bytes), 10 ≤ t → t ≤ 14 →
      scanStepAcc t f acc = acc := fun t f acc h1 h2 => by
    have h7 : ¬ (t ≤ 7) := by omega
    have h9 : (t == 9) = false := beq_eq_false_iff_ne.mpr (by omega)
    cases f with
    | nil => simp [scanStepAcc]
    | cons _ _ => simp [scanStepAcc, h7, h9, h2]
  have hScan : ScanTo s0 ([], false, []) (pre, st.pendingPreKey, suf) := by
    have hle_s0 : (encStateUnderExtras x0 st).length = s0.length := rfl
    simp only [encStateUnderExtras, List.length_append] at hle_s0
    rw [← List.append_nil s0]
    simp only [s0, encStateUnderExtras, List.append_assoc]
    refine scanTo_uint32Field 1 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_bytesField 2 (by omega) (by omega) _ _ (hBytesLen 2 _ (by omega)) _ _ ?_
    refine scanTo_bytesField 3 (by omega) (by omega) _ _ (hBytesLen 3 _ (by omega)) _ _ ?_
    refine scanTo_bytesField 4 (by omega) (by omega) _ _ (hBytesLen 4 _ (by omega)) _ _ ?_
    refine scanTo_uint32Field 5 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_msgField 6 (by omega) (by omega) _ _ (hMsgLen 6 _ (by omega)) _ _ ?_
    simp only [hAccLow 1 _ _ (by omega), hAccLow 2 _ _ (by omega), hAccLow 3 _ _ (by omega),
      hAccLow 4 _ _ (by omega), hAccLow 5 _ _ (by omega), hAccLow 6 _ _ (by omega), List.nil_append]
    refine scanTo_receiverChains _ _ (by omega) _ _ _ _ ?_
    change ScanTo _ (pre, false, []) _
    refine scanTo_msgField 9 (by omega) (by omega) _ _ (hMsgLen 9 _ (by omega)) _ _ ?_
    have htag9 :
        scanStepAcc 9 (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x0.pending) else none))
          (pre, false, []) = (pre, st.pendingPreKey, []) := by
      cases st.pendingPreKey with
      | false => rfl
      | true => simp [msgField, scanStepAcc, List.isEmpty_eq_false_iff.mpr (lenField_ne_nil 9 _)]
    rw [htag9]
    refine scanTo_uint32Field 10 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_uint32Field 11 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_bytesField 13 (by omega) (by omega) _ _ (hBytesLen 13 _ (by omega)) _ _ ?_
    refine scanTo_msgField 14 (by omega) (by omega) _ _ (hMsgLen 14 _ (by omega)) _ _ ?_
    refine scanTo_bytesField 15 (by omega) (by omega) _ _ (hBytesLen 15 _ (by omega)) _ _ ?_
    rw [hAccDrop 10 _ _ (by omega) (by omega), hAccDrop 11 _ _ (by omega) (by omega),
      hAccDrop 13 _ _ (by omega) (by omega), hAccDrop 14 _ _ (by omega) (by omega)]
    have h15 : scanStepAcc 15 suf (pre, st.pendingPreKey, []) = (pre, st.pendingPreKey, suf) := by
      cases suf with
      | nil => simp [scanStepAcc]
      | cons _ _ => simp [scanStepAcc]
    rw [h15]
    intro n _
    cases n with
    | zero | succ _ => rfl
  change rewrapSessionRecord x1 (lenField 1 s0) = _
  unfold rewrapSessionRecord lenField
  rw [List.append_assoc, decodeKey_encodeKey 1 .lengthDelimited _ (by omega) (by omega)]
  have htoNat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  simp only [decodeVarint_encodeVarint, htoNat, beq_self_eq_true, ↓reduceIte, hScan s0.length le_rfl,
    encodeRecordUnderExtras, msgField, lenField, encStateUnderExtras, pre, suf, st, List.append_assoc]

/-! ## 3. Black-box `keygen` ↔ legacy CLI adversary wrapper `wkgAdv` -/

@[expose] def bv256LowU32 (r : BitVec 256) : BitVec 32 :=
  let bs := keyToBytes32 r
  BitVec.ofNat 32
    ((bs.getD 0 0#8).toNat + 256 * ((bs.getD 1 0#8).toNat +
      256 * ((bs.getD 2 0#8).toNat + 256 * (bs.getD 3 0#8).toNat)))

@[expose] def clampScalar25519_32 (sk : SignalPqxdh.Bytes) : SignalPqxdh.Bytes :=
  if sk.length == 32 then SignalPqxdh.clampScalar25519 sk else sk

@[expose] def shiftBundleUp (b : SignalPqxdh.PreKeyBundleInput) : SignalPqxdh.PreKeyBundleInput :=
  { b with
    spkId := b.spkId + 1
    opkB? := b.opkB?.map fun (id, pk) => (id + 1, pk)
    pqspkId := b.pqspkId + 1 }

@[expose] def shiftBundleDown (b : SignalPqxdh.PreKeyBundleInput) : SignalPqxdh.PreKeyBundleInput :=
  { b with
    spkId := b.spkId - 1
    opkB? := b.opkB?.map fun (id, pk) => (id - 1, pk)
    pqspkId := b.pqspkId - 1 }

@[expose] def shiftHdrUp (h : SignalPqxdh.HandshakeHdr) : SignalPqxdh.HandshakeHdr :=
  { h with
    spkId := h.spkId + 1
    opkId? := h.opkId?.map (· + 1)
    pqspkId := h.pqspkId + 1 }

@[expose] def shiftHdrDown (h : SignalPqxdh.HandshakeHdr) : SignalPqxdh.HandshakeHdr :=
  { h with
    spkId := h.spkId - 1
    opkId? := h.opkId?.map (· - 1)
    pqspkId := h.pqspkId - 1 }

@[expose] def translateKeyIndQDown {S : Setup} :
    SignalPqxdh.KeyIndQuery S → SignalPqxdh.KeyIndQuery S
  | .initiateOPK u i bnd => .initiateOPK u i (shiftBundleDown bnd)
  | .initiateNoOPK u i bnd => .initiateNoOPK u i (shiftBundleDown bnd)
  | .acceptOPK k j o hdr => .acceptOPK k j o (shiftHdrDown hdr)
  | .acceptNoOPK k j l hdr => .acceptNoOPK k j l (shiftHdrDown hdr)
  | q => q

@[expose] def translateKeyIndRUp : SignalPqxdh.KeyIndResponse → SignalPqxdh.KeyIndResponse
  | .corrResp sk1 sk2 => .corrResp (clampScalar25519_32 sk1) (clampScalar25519_32 sk2)
  | .bundleResp bnd => .bundleResp (shiftBundleUp bnd)
  | .hdrResp hdr => .hdrResp (shiftHdrUp hdr)
  | .initUnfreshResp dk hdr => .initUnfreshResp dk (shiftHdrUp hdr)
  | .spkSkResp sk => .spkSkResp (clampScalar25519_32 sk)
  | r => r

@[expose] def keygenExtrasA (randRegIdA randRegIdB : BitVec 32)
    (hdr1 : SignalPqxdh.HandshakeHdr) : RecordExtras :=
  let base : PublicKey := ⟨u8Vec 32 hdr1.ekAPk⟩
  { pending :=
      { preKeyId := hdr1.opkId?.map (fun id => BitVec.ofNat 32 id.toNat)
        signedPreKeyId := BitVec.ofNat 32 hdr1.spkId.toNat
        baseKey := base
        timestamp := 0#64 }
    kyber := some
      { preKeyId := BitVec.ofNat 32 hdr1.pqspkId.toNat
        ciphertext := kyberKey (u8Vec SignalPqxdh.kyberCtLen hdr1.kemCt) }
    remoteRegistrationId := randRegIdB
    localRegistrationId := randRegIdA
    aliceBaseKey := base.serialize }

@[expose] def keygenExtrasB (randRegIdB bobRemoteRegId : BitVec 32)
    (hdr1 : SignalPqxdh.HandshakeHdr) : RecordExtras :=
  let base : PublicKey := ⟨u8Vec 32 hdr1.ekAPk⟩
  { pending := { preKeyId := none, signedPreKeyId := 0#32, baseKey := base, timestamp := 0#64 }
    kyber := none
    remoteRegistrationId := bobRemoteRegId
    localRegistrationId := randRegIdB
    aliceBaseKey := base.serialize }

structure WkgInstMeta where
  randRegIdA : BitVec 32
  randRegIdB : BitVec 32
  bobRemoteRegId : BitVec 32
  hdr1 : SignalPqxdh.HandshakeHdr
  origRegIdA : BitVec 32
  hdr0 : SignalPqxdh.HandshakeHdr
  bobAcc : Bool := false
  aliceAcked : Bool := false

structure WkgState (S : Setup) where
  prins : List (Fin S.N_id × SignalPqxdh.Bytes × BitVec 32) := []
  bundles : List ((Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) := []
  opks : List ((Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × SignalPqxdh.Bytes) := []
  sends : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput ×
    SignalPqxdh.HandshakeHdr) := []
  insts : ℕ → Option WkgInstMeta := fun _ => none

@[expose] def stepWkgMirrorNonInit {S : Setup} (σ : WkgState S)
    (kq0 : SignalPqxdh.KeyIndQuery S) (kr0 : SignalPqxdh.KeyIndResponse) : WkgState S :=
  match kq0, kr0 with
  | .genSPK u j, .bundleResp bnd =>
      { σ with bundles := ((u, j), (bnd.spkB, bnd.pqspkB)) :: σ.bundles }
  | .genOPK u j o, .pkResp pk =>
      { σ with opks := ((u, j, o), pk) :: σ.opks }
  | .initiateOPK u i bnd, .hdrResp hdr =>
      { σ with sends := (.sendOPK u i, bnd, hdr) :: σ.sends }
  | .initiateNoOPK u i bnd, .hdrResp hdr =>
      { σ with sends := (.sendNoOPK u i, bnd, hdr) :: σ.sends }
  | _, _ => σ

@[expose] def guardPromoteWkg {S : Setup} (σ : WkgState S)
    (sid : SignalPqxdh.SessionId S) : Option WkgInstMeta := do
  let (_, bnd0, hdr0) ← σ.sends.find? (fun (s, _, _) => s == sid)
  let ((u_resp, j_resp), _) ← σ.bundles.find? fun ((_, j), (spkB, pqspkB)) =>
    spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
      hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val
  let (_, _, randRegIdB) ← σ.prins.find? fun (u', pk, _) => u' == u_resp && pk == bnd0.ikB
  let opkOk : Bool :=
    match bnd0.opkB? with
    | none => true
    | some (opkId, opkPk) =>
        σ.opks.any fun ((u', j', o), pk) =>
          u' == u_resp && j' == j_resp && UInt32.ofNat o.val == opkId &&
            o.val == opkId.toNat && pk == opkPk
  if !opkOk then none
  else
    let origRegIdA := bhInitRegId sid
    let randRegIdA :=
      ((bhDrvSessionInitPrin? sid).bind fun u =>
        (σ.prins.find? fun (u', _, _) => u' == u).map (·.2.2)).getD origRegIdA
    let hdr1 := shiftHdrUp hdr0
    some {
      randRegIdA := randRegIdA
      randRegIdB := randRegIdB
      bobRemoteRegId := randRegIdA
      hdr1 := hdr1
      origRegIdA := origRegIdA
      hdr0 := hdr0
      bobAcc := false
      aliceAcked := false
    }

@[expose] def wkgLiftUnif {S : Setup} {ℓ : ℕ} {α : Type} (c : ProbComp α) :
    OracleComp (cliGameSpec S ℓ (BitVec 512)) α :=
  simulateQ (QueryImpl.mk fun n => query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl n)))) c

@[expose] def wkgWithInst {S : Setup} {ℓ : ℕ} {α : Type}
    (qStart i : ℕ) (defaultVal : α)
    (f : WkgState S → WkgInstMeta →
      StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α) :
    StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α := do
  if !(i < qStart) then return defaultVal
  else
    let σ ← get
    match σ.insts i with
    | none => return defaultVal
    | some im => f σ im

@[expose] def wkgHandle (S : Setup) (ℓ qStart : ℕ) :
    QueryImpl (cliGameSpec S ℓ (BitVec 512))
      (StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512)))) :=
  QueryImpl.mk fun q =>
  match q with
  | .inl (.inl (.inl n)) =>
      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl n))))
  | .inl (.inl (.inr kq)) =>
      match kq with
      | .roQuery secrets =>
          StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inr (.roQuery secrets)))))
      | .genOPK u j o => do
          let σ ← get
          if !σ.prins.any (fun (u', _, _) => u' == u) then
            return .noneResp
          else
            let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inl (.inl (.inr (.genOPK u j o)))))
            set (stepWkgMirrorNonInit σ (.genOPK u j o) kr0)
            return translateKeyIndRUp kr0
      | .initPrin u => do
          let kr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
            (.inl (.inl (.inr (.initPrin u)))))
          match kr with
          | .initPrinResp ikPk ikSignPk =>
              let r256 ← StateT.lift (wkgLiftUnif (S := S) (ℓ := ℓ) ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
              let randReg := bv256LowU32 r256
              modify fun σ => { σ with prins := (u, ikPk, randReg) :: σ.prins }
              return .initPrinResp ikPk ikSignPk
          | _ => return translateKeyIndRUp kr
      | _ => do
          let kq0 := translateKeyIndQDown kq
          let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
            (.inl (.inl (.inr kq0))))
          modify fun σ => stepWkgMirrorNonInit σ kq0 kr0
          return translateKeyIndRUp kr0
  | .inl (.inr (.startDR sid)) => do
      let optIdx ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inr (.startDR sid))))
      match optIdx with
      | none => return none
      | some idx =>
          let σ ← get
          match guardPromoteWkg σ sid with
          | none => return some idx
          | some im =>
              set { σ with insts := fun j => if j = idx then some im else σ.insts j }
              return some idx
  | .inr ⟨i, sq⟩ =>
      match sq with
      | .inl (.inl (.inl (.inl (p, m, r)))) =>
          wkgWithInst qStart i (none : Option Bytes) fun _ im => do
            let optC0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩))
            match optC0 with
            | none => return none
            | some c0 =>
                if p == .B || im.aliceAcked then return some c0
                else
                  match bhDecodePreKeyMsgE c0 with
                  | some m0 =>
                      return some (wirePrekey ::
                        (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 m0.inner).bytes)
                  | none => return some c0
      | .inl (.inl (.inl (.inr (p, m0, m1, r)))) =>
          wkgWithInst qStart i (none : Option Bytes) fun _ im => do
            let optC0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))
            match optC0 with
            | none => return none
            | some c0 =>
                if p == .B || im.aliceAcked then return some c0
                else
                  match bhDecodePreKeyMsgE c0 with
                  | some msg0 =>
                      return some (wirePrekey ::
                        (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 msg0.inner).bytes)
                  | none => return some c0
      | .inl (.inl (.inr (.A, c))) =>
          wkgWithInst qStart i none fun σ im => do
            let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩))
            match optRr with
            | some (.accepted _ _ _) =>
                let im' := { im with aliceAcked := true }
                set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                return optRr
            | _ => return optRr
      | .inl (.inr (.A, c)) =>
          wkgWithInst qStart i none fun σ im => do
            let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inr (.A, c))⟩))
            match optRr with
            | some (.accepted _ _ _) =>
                let im' := { im with aliceAcked := true }
                set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                return optRr
            | _ => return optRr
      | .inl (.inl (.inr (.B, c))) =>
          wkgWithInst qStart i none fun σ im =>
            match bhDecodePreKeyMsgE c with
            | some m =>
                match bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
                | none => do
                    let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                      (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                    return none
                | some inner =>
                    if inner.isEmpty then do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                      return none
                    else if !im.bobAcc then do
                      let c0 := wirePrekey ::
                        (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 inner).bytes
                      let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))
                      match optRr with
                      | some (.accepted _ _ _) =>
                          let im' := { im with bobRemoteRegId := m.regId, bobAcc := true }
                          set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                          return optRr
                      | _ => return optRr
                    else if (bhDecodePreKeyMsgE inner).isSome then do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                      return none
                    else
                      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, wireWhisper :: inner)))⟩))
            | none =>
                StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                  (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))
      | .inl (.inr (.B, c)) =>
          wkgWithInst qStart i none fun _ im =>
            match bhDecodePreKeyMsgE c with
            | some m =>
                if !im.bobAcc then do
                  let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                    (.inr ⟨i, .inl (.inr (.B, []))⟩))
                  return none
                else if decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                    decide (m.inner.length + 2048 < 2 ^ 32) then
                  match bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
                  | none => do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inr (.B, []))⟩))
                      return none
                  | some inner =>
                      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inr (.B, wireWhisper :: inner))⟩))
                else do
                  let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                    (.inr ⟨i, .inl (.inr (.B, []))⟩))
                  return none
            | none =>
                StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                  (.inr ⟨i, .inl (.inr (.B, c))⟩))
      | .inr p =>
          wkgWithInst qStart i none fun _ im => do
            let optBs ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inr p⟩))
            match optBs with
            | none => return none
            | some bs =>
                let x1 := match p with
                  | .A => keygenExtrasA im.randRegIdA im.randRegIdB im.hdr1
                  | .B => keygenExtrasB im.randRegIdB im.bobRemoteRegId im.hdr1
                return some { bs with bytes := rewrapSessionRecord x1 bs.bytes }

@[expose] def wkgAdv (S : Setup) (ℓ qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) : CliGameAdversary S ℓ (BitVec 512) :=
  ⟨Prod.fst <$> (simulateQ (wkgHandle S ℓ qStart) A.run).run {}⟩

private theorem simulateQ_run_stateT_of_step_le_kg
    {ι κ σ α : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    {P_src : κ → Prop} [DecidablePred P_src] {P_tgt : ι → Prop} [DecidablePred P_tgt]
    {impl : QueryImpl G (StateT σ (OracleComp T))}
    (hstep : ∀ q s, ((impl q).run s).IsQueryBoundP P_tgt (if P_src q then 1 else 0))
    {oa : OracleComp G α} {n : ℕ}
    (hoa : oa.IsQueryBoundP P_src n) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP P_tgt n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      rw [simulateQ_query_bind, StateT.run_bind]
      by_cases hp : P_src q
      · have hpos : 0 < n := hoa.1.resolve_left (not_not.mpr hp)
        refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (by simpa [hp] using hoa.2 z.1) z.2).mono ?_
        simp only [hp, ↓reduceIte]
        omega
      · refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (by simpa [hp] using hoa.2 z.1) z.2).mono ?_
        simp only [hp, ↓reduceIte]
        omega

private theorem isQueryBoundP_lift_query_bind {ι σ α : Type} {spec : OracleSpec ι}
    {P : ι → Prop} [DecidablePred P] (q : ι) {n : ℕ} (hn : P q → 1 ≤ n)
    {k : spec.Range q → StateT σ (OracleComp spec) α} (s : σ)
    (hk : ∀ x, ((k x).run s).IsQueryBoundP P 0) :
    (((StateT.lift (query (spec := spec) q) :
      StateT σ (OracleComp spec) (spec.Range q)) >>= k).run s).IsQueryBoundP P n := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  have hq : (query (spec := spec) q : OracleComp spec (spec.Range q)).IsQueryBoundP P n := by
    change (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)).IsQueryBoundP P n
    rw [isQueryBoundP_query_iff]
    intro h
    have := hn h
    omega
  exact (isQueryBoundP_bind hq (m := 0) (fun x _ => hk x)).mono (by omega)

theorem wkgHandle_step_queryBound {S : Setup} {ℓ qStart : ℕ}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    (hUnif : ∀ n, ¬ P (.inl (.inl (.inl n))))
    (hKi : ∀ kq, P (.inl (.inl (.inr (translateKeyIndQDown kq)))) → P (.inl (.inl (.inr kq))))
    (hSm : ∀ i sq₁ sq₂, P (.inr ⟨i, sq₁⟩) → P (.inr ⟨i, sq₂⟩)) :
    ∀ q σ, ((wkgHandle S ℓ qStart q).run σ).IsQueryBoundP P (if P q then 1 else 0) := by
  intro q σ
  have hSame : ∀ (q' : (cliGameSpec S ℓ (BitVec 512)).Domain), P q' → 1 ≤ if P q' then 1 else 0 :=
    fun _ h => by simp [h]
  have hLiftQ : ∀ (q' : (cliGameSpec S ℓ (BitVec 512)).Domain) {m : ℕ}, (P q' → 1 ≤ m) →
      ((StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) q') :
        StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) _).run σ).IsQueryBoundP P m :=
    fun q' _ hm => by
      simpa [bind_pure] using isQueryBoundP_lift_query_bind (spec := cliGameSpec S ℓ (BitVec 512))
        (k := pure) q' hm σ fun _ => by simp [StateT.run_pure]
  have hWithInst : ∀ {α : Type} {i m : ℕ} {defaultVal : α}
      {f : WkgState S → WkgInstMeta → StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α},
      (∀ im, ((f σ im).run σ).IsQueryBoundP P m) → ((wkgWithInst qStart i defaultVal f).run σ).IsQueryBoundP P m :=
    fun hf => by
      unfold wkgWithInst
      split_ifs
      · simp [StateT.run_pure]
      · simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases σ.insts _ with
        | none => simp [StateT.run_pure]
        | some im => exact hf im
  rcases q with ((n | kq) | cq) | ⟨i, sq⟩
  · exact hLiftQ _ (fun h => absurd h (hUnif n))
  · cases kq with
    | roQuery secrets => exact hLiftQ _ (hSame _)
    | genOPK u j o =>
        simp only [wkgHandle, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · simp [StateT.run_pure]
        · exact isQueryBoundP_lift_query_bind _ (hSame _) σ fun _ => by simp [StateT.run_set]
    | initPrin u =>
        exact isQueryBoundP_lift_query_bind _ (hSame _) σ fun kr => by
          cases kr with
          | initPrinResp ikPk ikSignPk =>
              simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
              have hUnifZ : ∀ {α : Type} (c : ProbComp α),
                  (wkgLiftUnif (S := S) (ℓ := ℓ) c).IsQueryBoundP P 0 := by
                intro α c
                unfold wkgLiftUnif
                induction c using OracleComp.inductionOn with
                | pure a => simp [simulateQ_pure]
                | query_bind m cont ih =>
                    rw [simulateQ_query_bind]
                    have h0 : (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl m))) :
                        OracleComp (cliGameSpec S ℓ (BitVec 512)) _).IsQueryBoundP P 0 := by
                      change (liftM (OracleSpec.query _) : OracleComp _ _).IsQueryBoundP P 0
                      rw [isQueryBoundP_query_iff]
                      exact fun h => absurd h (hUnif m)
                    exact (isQueryBoundP_bind h0 (m := 0) (fun u _ => ih u)).mono (by omega)
              exact (isQueryBoundP_bind (hUnifZ _) (m := 0) fun _ _ => by
                simp [StateT.run_modify]).mono (by omega)
          | _ => simp [StateT.run_pure]
    | _ =>
        refine isQueryBoundP_lift_query_bind _ ?_ σ fun _ => by simp [StateT.run_modify]
        intro h
        have := hKi _ h
        simp [this]
  · cases cq with
    | startDR sid =>
        exact isQueryBoundP_lift_query_bind _ (hSame _) σ fun optIdx => by
          cases optIdx with
          | none => simp [StateT.run_pure]
          | some idx =>
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases guardPromoteWkg σ sid with
              | none => simp [StateT.run_pure]
              | some _ => simp [StateT.run_set]
  · have hSmLe : ∀ sq', P (.inr ⟨i, sq'⟩) → 1 ≤ if P (.inr ⟨i, sq⟩) then 1 else 0 := fun sq' h => by
      have hq : P (.inr ⟨i, sq⟩) := hSm i sq' sq h
      simp [hq]
    have hSmPure : ∀ sq' {α : Type} (v : α),
        (((StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr ⟨i, sq'⟩)) >>=
          fun _ => (pure v : StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α)).run σ)).IsQueryBoundP
          P (if P (.inr ⟨i, sq⟩) then 1 else 0) := fun sq' _ _ =>
      isQueryBoundP_lift_query_bind _ (hSmLe sq') σ fun _ => by simp [StateT.run_pure]
    have hP0 : ∀ {α : Type} (v : α),
        ((pure v : StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α).run σ).IsQueryBoundP P 0 :=
      fun _ => by simp [StateT.run_pure]
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · exact hWithInst fun _ => isQueryBoundP_lift_query_bind _ (hSame _) σ fun optC0 => by
        cases optC0 with
        | none => exact hP0 _
        | some c0 =>
            dsimp only
            split
            · exact hP0 _
            · cases bhDecodePreKeyMsgE c0 with
              | none | some _ => exact hP0 _
    · exact hWithInst fun _ => isQueryBoundP_lift_query_bind _ (hSame _) σ fun optC0 => by
        cases optC0 with
        | none => exact hP0 _
        | some c0 =>
            dsimp only
            split
            · exact hP0 _
            · cases bhDecodePreKeyMsgE c0 with
              | none | some _ => exact hP0 _
    · cases p with
      | A =>
          exact hWithInst fun _ => isQueryBoundP_lift_query_bind _ (hSame _) σ fun optRr => by
            cases optRr with
            | none => exact hP0 _
            | some rr =>
                cases rr with
                | rejected => exact hP0 _
                | accepted _ _ _ => simp [StateT.run_set]
      | B =>
          refine hWithInst fun im => ?_
          cases bhDecodePreKeyMsgE c with
          | none => exact hLiftQ _ (hSame _)
          | some m =>
              cases bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
              | none => exact hSmPure _ none
              | some inner =>
                  dsimp only
                  split
                  · exact hSmPure _ none
                  · split
                    · exact isQueryBoundP_lift_query_bind _ (hSmLe _) σ fun optRr => by
                        cases optRr with
                        | none => exact hP0 _
                        | some rr =>
                            cases rr with
                            | rejected => exact hP0 _
                            | accepted _ _ _ => simp [StateT.run_set]
                    · split
                      · exact hSmPure _ none
                      · exact hLiftQ _ (hSmLe _)
    · cases p with
      | A =>
          exact hWithInst fun _ => isQueryBoundP_lift_query_bind _ (hSame _) σ fun optRr => by
            cases optRr with
            | none => exact hP0 _
            | some rr =>
                cases rr with
                | rejected => exact hP0 _
                | accepted _ _ _ => simp [StateT.run_set]
      | B =>
          refine hWithInst fun im => ?_
          cases bhDecodePreKeyMsgE c with
          | none => exact hLiftQ _ (hSame _)
          | some m =>
              dsimp only
              split
              · exact hSmPure _ none
              · split
                · cases bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
                  | none => exact hSmPure _ none
                  | some _ => exact hLiftQ _ (hSmLe _)
                · exact hSmPure _ none
    · exact hWithInst fun _ => isQueryBoundP_lift_query_bind _ (hSame _) σ fun optBs => by
        cases optBs with
        | none | some _ => exact hP0 _

theorem wkgAdv_isQueryBoundP {S : Setup} {ℓ qStart n : ℕ}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    (hUnif : ∀ m, ¬ P (.inl (.inl (.inl m))))
    (hKi : ∀ kq, P (.inl (.inl (.inr (translateKeyIndQDown kq)))) → P (.inl (.inl (.inr kq))))
    (hSm : ∀ i sq₁ sq₂, P (.inr ⟨i, sq₁⟩) → P (.inr ⟨i, sq₂⟩))
    {A : CliGameAdversary S ℓ (BitVec 512)} (hA : A.run.IsQueryBoundP P n) :
    (wkgAdv S ℓ qStart A).run.IsQueryBoundP P n := by
  unfold wkgAdv
  rw [map_eq_bind_pure_comp]
  exact (isQueryBoundP_bind
    (simulateQ_run_stateT_of_step_le_kg (wkgHandle_step_queryBound hUnif hKi hSm) hA {})
    (m := 0) (fun _ _ => by simp)).mono (by omega)

theorem wkgAdv_perInstanceBounded {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {A : CliGameAdversary S ℓ (BitVec 512)}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliGameAdversaryPerInstanceBounded (wkgAdv S ℓ qStart A) b qStart qs := by
  rcases hA with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
  have hKiId : ∀ {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P] {n : ℕ},
      (∀ m, ¬ P (.inl (.inl (.inl m)))) →
      (∀ i sq, ¬ P (.inr ⟨i, sq⟩)) →
      (∀ kq, P (.inl (.inl (.inr (translateKeyIndQDown kq)))) → P (.inl (.inl (.inr kq)))) →
      A.run.IsQueryBoundP P n → (wkgAdv S ℓ qStart A).run.IsQueryBoundP P n := fun hu hsm hk h =>
    wkgAdv_isQueryBoundP hu hk (fun i sq₁ _ h' => absurd h' (hsm i sq₁)) h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_,
      wkgAdv_isQueryBoundP (fun _ => by simp) (fun _ h => h) (fun _ _ _ h => h) h7⟩, ?_,
    fun k hk => wkgAdv_isQueryBoundP (fun _ => by simp [bhIsInstQueryWithSpqr]) (fun _ h => h)
      (fun _ _ _ h => by simpa [bhIsInstQueryWithSpqr] using h) (h9 k hk)⟩
  all_goals exact hKiId (fun _ => by simp) (fun _ _ => by simp) (fun kq h => by
    cases kq
    all_goals exact h) (by assumption)

/-! ## 4. HNDL `.revealDhSecrets` RFC 7748 clamping wrapper (`clampRevDhCli`) -/

/-- Clamp the three RFC 7748 long-term/pre-key scalar lists returned by `.revealDhSecrets`
(leaving `ekSks` raw, matching `keygen`'s on-disk storage in `StatementPqKeygen` and `liftKst`). -/
@[expose] def clampDhSecretsResp : SignalPqxdh.KeyIndResponse → SignalPqxdh.KeyIndResponse
  | .dhSecretsResp iks spks opks eks =>
      .dhSecretsResp (iks.map clampScalar25519_32) (spks.map clampScalar25519_32)
        (opks.map clampScalar25519_32) eks
  | r => r

/-- Stateless query interceptor applying `clampDhSecretsResp` strictly to `.revealDhSecrets`
responses and forwarding every other query untouched. -/
@[expose] def clampRevDhCliStep {S : Setup} {ℓ : ℕ} :
    QueryImpl (cliGameSpec S ℓ (BitVec 512)) (OracleComp (cliGameSpec S ℓ (BitVec 512))) where
  toFun
  | .inl (.inl (.inr .revealDhSecrets)) =>
      clampDhSecretsResp <$>
        query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inr .revealDhSecrets)))
  | q => query (spec := cliGameSpec S ℓ (BitVec 512)) q

/-- Stateless CLI adversary wrapper that RFC 7748-clamps `.revealDhSecrets` responses (matching
`keygen`'s clamped `ik`/`spk`/`opk` storage and `liftKst`), allowing HNDL Hop A3 and Hop B to reuse
`wkgAdv` and `cliDslBA_hop1Keygen` verbatim. -/
@[expose] def clampRevDhCli {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) : CliGameAdversary S ℓ (BitVec 512) :=
  ⟨simulateQ clampRevDhCliStep A.run⟩

theorem clampRevDhCli_isQueryBoundP {S : Setup} {ℓ n : ℕ}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    {A : CliGameAdversary S ℓ (BitVec 512)} (hA : A.run.IsQueryBoundP P n) :
    (clampRevDhCli A).run.IsQueryBoundP P n := by
  have hAux : ∀ {α : Type} (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) {m : ℕ},
      oa.IsQueryBoundP P m → (simulateQ clampRevDhCliStep oa).IsQueryBoundP P m := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro m _
        exact isQueryBoundP_pure P a m
    | query_bind q k ih =>
        intro m hm
        rw [isQueryBoundP_query_bind_iff] at hm
        rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have hstep : ∃ f : (cliGameSpec S ℓ (BitVec 512)).Range q → (cliGameSpec S ℓ (BitVec 512)).Range q,
            clampRevDhCliStep q = f <$> query (spec := cliGameSpec S ℓ (BitVec 512)) q := by
          rcases q with ((_ | kq) | _) | _
          · exact ⟨id, by simp [clampRevDhCliStep, id_map]⟩
          · cases kq with
            | revealDhSecrets => exact ⟨clampDhSecretsResp, rfl⟩
            | _ => exact ⟨id, by simp [clampRevDhCliStep, id_map]⟩
          · exact ⟨id, by simp [clampRevDhCliStep, id_map]⟩
          · exact ⟨id, by simp [clampRevDhCliStep, id_map]⟩
        obtain ⟨f, hf⟩ := hstep
        rw [hf]
        change (f <$> query (spec := cliGameSpec S ℓ (BitVec 512)) q >>=
            fun r => simulateQ clampRevDhCliStep (k r)).IsQueryBoundP P m
        rw [bind_map_left]
        change ((liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) q) :
            OracleComp (cliGameSpec S ℓ (BitVec 512)) _) >>=
            fun r => simulateQ clampRevDhCliStep (k (f r))).IsQueryBoundP P m
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨hm.1, fun r => ih (f r) (hm.2 (f r))⟩
  exact hAux A.run hA

theorem clampRevDhCli_perInstanceBounded {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {A : CliGameAdversary S ℓ (BitVec 512)}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliGameAdversaryPerInstanceBounded (clampRevDhCli A) b qStart qs :=
  ⟨⟨clampRevDhCli_isQueryBoundP hA.1.1,
    clampRevDhCli_isQueryBoundP hA.1.2.1,
    clampRevDhCli_isQueryBoundP hA.1.2.2.1,
    clampRevDhCli_isQueryBoundP hA.1.2.2.2.1,
    clampRevDhCli_isQueryBoundP hA.1.2.2.2.2.1,
    clampRevDhCli_isQueryBoundP hA.1.2.2.2.2.2.1,
    clampRevDhCli_isQueryBoundP hA.1.2.2.2.2.2.2⟩,
   clampRevDhCli_isQueryBoundP hA.2.1,
   fun k hk => clampRevDhCli_isQueryBoundP (hA.2.2 k hk)⟩

theorem clampRevDhCli_honestSendCoins {S : Setup} {ℓ : ℕ}
    {A : CliGameAdversary S ℓ (BitVec 512)}
    (hHC : CryptoVerification.E2E.CliHonestSendCoins A) :
    CryptoVerification.E2E.CliHonestSendCoins (clampRevDhCli A) :=
  clampRevDhCli_isQueryBoundP hHC

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
