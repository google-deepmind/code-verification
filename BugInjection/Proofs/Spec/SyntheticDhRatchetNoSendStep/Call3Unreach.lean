/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.ReachCk0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg

/-!
# Call 3 Vacuous `RealHooksAgreeOnInput` via Protobuf `sender_chain.chain_key.key` Scanner

Scans `RecordStructure` bytes for `current_session.sender_chain.chain_key.key` (`sessionSenderChainKey`),
proves round-trip correctness on `encodeRecordUnderExtras`, and combines with
`ReachCk0.reachable_senderChain_ne_ck0` to discharge `RealHooksAgreeOnInput dhRatchetHooks0`
vacuously on Bob's mutated Call 3 input.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.Call3Unreach

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey GhostState ReceiverChain SenderChain)
open CryptoVerification.E2E (
  RecordExtras bytesField encChainKey encPendingKyberX encPendingPreKeyX encReceiverChain
  encSenderChain encStateUnderExtras encodeRecordUnderExtras lenField msgField uint32Field
)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeVarint mergeBytes mergeBytes_encode mergeUint32 mergeUint32_encode
)
open CryptoVerification.RecordCodecs (LoopsTo decodeFieldsLoop loopsTo_field loopsTo_nil)
open CryptoVerification.SignalSession (
  Inputs PqParty PqxdhPartyInSpecDomain baseKeysFile coinsFile encodeDir filesOf
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile pqInputs signedPreKeyFile
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  RegularFileList mem_of_filesOf_eq_some normalizePath_dir_nat_suf regularFileList_coins
  regularFileList_encodeDir
)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhRatchetHooks0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ReachCk0 (
  dhCk0Bytes dhP0 reachable_senderChain_ne_ck0
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## Minimal Protobuf Scanner Extracting `sender_chain.chain_key.key` -/

@[expose] def mergeChainKeyField (acc : Option HwBytes) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option HwBytes × HwBytes) :=
  match tag with
  | 1 => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => (some v, r)
  | _ =>
    match wt with
    | .varint => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
    | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc, r)
    | _ => none

@[expose] def mergeSenderChainField (acc : Option HwBytes) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option HwBytes × HwBytes) :=
  match tag with
  | 1 | 2 | 4 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | 3 => (mergeBytes wt bs).bind fun (ckBytes, rest) =>
      (decodeFieldsLoop mergeChainKeyField ckBytes.length none ckBytes).map
        fun v => (v, rest)
  | _ =>
    match wt with
    | .varint => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
    | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc, r)
    | _ => none

@[expose] def mergeSessionCkField (acc : Option HwBytes) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option HwBytes × HwBytes) :=
  match tag with
  | 1 | 5 | 10 | 11 => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
  | 2 | 3 | 4 | 7 | 9 | 13 | 14 | 15 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | 6 => (mergeBytes wt bs).bind fun (scBytes, rest) =>
      (decodeFieldsLoop mergeSenderChainField scBytes.length none scBytes).map
        fun v => (v, rest)
  | _ =>
    match wt with
    | .varint => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
    | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc, r)
    | _ => none

@[expose] def mergeRecordCkField (acc : Option HwBytes) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option HwBytes × HwBytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).bind fun (sessBytes, rest) =>
      (decodeFieldsLoop mergeSessionCkField sessBytes.length none sessBytes).map
        fun v => (v, rest)
  | 2 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | _ => none

/-- Extracts `current_session.sender_chain.chain_key.key` (bytes) from a serialized
`RecordStructure`. -/
@[expose] def sessionSenderChainKey (bs : HwBytes) : Option HwBytes :=
  (decodeFieldsLoop mergeRecordCkField bs.length none bs).join

private theorem option_map_eq_some {α β : Type} {x : Option α} {f : α → β} {a : α} {b : β}
    (hx : x = some a) (hf : f a = b) : x.map f = some b := by
  rw [hx, Option.map_some, hf]

private theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {a : α} {b : β}
    (hx : x = some a) (hf : f a = some b) : x.bind f = some b := by
  rw [hx]; exact hf

private theorem lenField_length_ge (tag : Nat) (b : HwBytes) :
    b.length ≤ (lenField tag b).length := by
  unfold lenField; simp only [List.length_append]; omega

private theorem bytesField_val_lt {tag : Nat} {b : HwBytes} {B : Nat}
    (h : (bytesField tag b).length < B) (hB : 0 < B) : b.length < B := by
  unfold bytesField at h
  split_ifs at h with hb
  · subst hb; simpa using hB
  · exact Nat.lt_of_le_of_lt (lenField_length_ge tag b) h

private theorem mem_flatten_length_le {α : Type} (f : α → HwBytes) {x : α} {xs : List α}
    (hx : x ∈ xs) : (f x).length ≤ ((xs.map f).flatten).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem loopsTo_lenField {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {m m' r : M} {v rest : HwBytes}
    (hmerge : mf m t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      some (m', rest))
    (h : LoopsTo mf m' rest r) :
    LoopsTo mf m (lenField t v ++ rest) r := by
  have hf := loopsTo_field mf t .lengthDelimited h1 h2 m m' r
    (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest
    (by simpa only [List.append_assoc] using hmerge) h
  simpa only [lenField, List.append_assoc] using hf

private theorem loopsTo_uint32Field_id {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {acc r : M} {x : BitVec 32} {rest : HwBytes}
    (hmerge : mf acc t .varint (encodeVarint (x.setWidth 64) ++ rest) = some (acc, rest))
    (h : LoopsTo mf acc rest r) :
    LoopsTo mf acc (uint32Field t x ++ rest) r := by
  unfold uint32Field; split_ifs with hx
  · simpa only [List.nil_append] using h
  · rw [List.append_assoc]
    exact loopsTo_field mf t .varint h1 h2 acc acc r (encodeVarint (x.setWidth 64)) rest hmerge h

private theorem loopsTo_bytesField_id {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {acc r : M} {v rest : HwBytes}
    (hmerge : v ≠ [] →
      mf acc t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
        some (acc, rest))
    (h : LoopsTo mf acc rest r) :
    LoopsTo mf acc (bytesField t v ++ rest) r := by
  unfold bytesField; split_ifs with hv
  · simpa only [List.nil_append] using h
  · exact loopsTo_lenField t h1 h2 (hmerge hv) h

private theorem loopsTo_msgField_step {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {m m' r : M} {ov : Option HwBytes} {rest : HwBytes}
    (hmerge : ∀ v, ov = some v →
      mf m t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
        some (m', rest))
    (hdef : ov = none → m' = m)
    (h : LoopsTo mf m' rest r) :
    LoopsTo mf m (msgField t ov ++ rest) r := by
  rcases ov with _ | v
  · rw [hdef rfl] at h; simpa only [msgField, List.nil_append] using h
  · simpa only [msgField] using loopsTo_lenField t h1 h2 (hmerge v rfl) h

private theorem loopsTo_receiverChains_id (rcs : List ReceiverChain) {acc r : Option HwBytes}
    {rest : HwBytes}
    (hlt : ∀ rc ∈ rcs, (encReceiverChain rc).length < 2 ^ 64)
    (h : LoopsTo mergeSessionCkField acc rest r) :
    LoopsTo mergeSessionCkField acc
      ((rcs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest) r := by
  induction rcs with
  | nil => simpa using h
  | cons rc tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    refine loopsTo_lenField 7 (by decide) (by decide) ?_
      (ih (fun c hc => hlt c (List.mem_cons_of_mem _ hc)))
    simp only [mergeSessionCkField]
    exact option_map_eq_some
      (mergeBytes_encode (encReceiverChain rc) _ (hlt rc (List.mem_cons.mpr (Or.inl rfl)))) rfl

private theorem decode_encChainKey (ck : ChainKey) :
    decodeFieldsLoop mergeChainKeyField (encChainKey ck).length none (encChainKey ck) =
      some (some (keyToBytes32 ck.key)) := by
  have hk_ne : keyToBytes32 ck.key ≠ [] := by
    intro h; have := congrArg List.length h; simp [keyToBytes32] at this
  have hk_lt : (keyToBytes32 ck.key).length < 2 ^ 64 := by simp [keyToBytes32]
  have henc : encChainKey ck = uint32Field 1 ck.index ++ (bytesField 2 (keyToBytes32 ck.key) ++ []) := by
    simp only [encChainKey, List.append_nil]
  rw [henc]
  refine (?_ : LoopsTo mergeChainKeyField none _ (some (keyToBytes32 ck.key))) _ (Nat.le_refl _)
  refine loopsTo_uint32Field_id 1 (by decide) (by decide)
    (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
  unfold bytesField
  simp only [hk_ne, ↓reduceIte]
  exact loopsTo_lenField 2 (by decide) (by decide)
    (option_map_eq_some (mergeBytes_encode _ [] hk_lt) rfl) (loopsTo_nil _ _)

private theorem decode_encSenderChain (sc : SenderChain)
    (hsc_lt : (encSenderChain sc).length < 2 ^ 64) :
    decodeFieldsLoop mergeSenderChainField (encSenderChain sc).length none (encSenderChain sc) =
      some (some (keyToBytes32 sc.chainKey.key)) := by
  have hp_lt : sc.ratchetKey.publicKey.serialize.length < 2 ^ 64 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  have hsk_lt : sc.ratchetKey.privateKey.bytes.toList.length < 2 ^ 64 := by
    simp
  have hck_lt : (encChainKey sc.chainKey).length < 2 ^ 64 := by
    have hge := lenField_length_ge 3 (encChainKey sc.chainKey)
    have hsub : (lenField 3 (encChainKey sc.chainKey)).length ≤ (encSenderChain sc).length := by
      unfold encSenderChain msgField
      simp only [List.length_append]
      omega
    omega
  have henc : encSenderChain sc =
      bytesField 1 sc.ratchetKey.publicKey.serialize ++
      (bytesField 2 sc.ratchetKey.privateKey.bytes.toList ++
      (lenField 3 (encChainKey sc.chainKey) ++ [])) := by
    simp only [encSenderChain, msgField, List.append_assoc, List.append_nil]
  rw [henc]
  refine (?_ : LoopsTo mergeSenderChainField none _ (some (keyToBytes32 sc.chainKey.key))) _ (Nat.le_refl _)
  refine loopsTo_bytesField_id 1 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ hp_lt) rfl) ?_
  refine loopsTo_bytesField_id 2 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ hsk_lt) rfl) ?_
  refine loopsTo_lenField 3 (by decide) (by decide) ?_ (loopsTo_nil _ _)
  simp only [mergeSenderChainField]
  refine option_bind_eq_some (mergeBytes_encode (encChainKey sc.chainKey) [] hck_lt) ?_
  exact option_map_eq_some (decode_encChainKey sc.chainKey) rfl

/-- On any `encodeRecordUnderExtras` output shorter than `2^64`, `sessionSenderChainKey` returns
`g.session.senderChain.map (fun sc => keyToBytes32 sc.chainKey.key)`. -/
theorem sessionSenderChainKey_encodeRecordUnderExtras (x : RecordExtras) (g : GhostState HwBytes)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 64) :
    sessionSenderChainKey (encodeRecordUnderExtras (fun _ => x) g) =
      g.session.senderChain.map (fun sc => keyToBytes32 sc.chainKey.key) := by
  rcases g with ⟨pty, st, ep, chs⟩
  unfold encodeRecordUnderExtras at hlen ⊢
  dsimp only at hlen ⊢
  have hsess_lt : (encStateUnderExtras x st).length < 2 ^ 64 := by
    have hge := lenField_length_ge 1 (encStateUnderExtras x st)
    unfold msgField at hlen
    exact Nat.lt_of_le_of_lt hge hlen
  have h64_pos : 0 < 2 ^ 64 := by decide
  have hrparts :
      (bytesField 2 st.localIdentity.serialize).length ≤ (encStateUnderExtras x st).length ∧
      (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD [])).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 4 (keyToBytes32 st.rootKey)).length ≤ (encStateUnderExtras x st).length ∧
      (msgField 6 (st.senderChain.map encSenderChain)).length ≤ (encStateUnderExtras x st).length ∧
      ((st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten).length ≤
        (encStateUnderExtras x st).length ∧
      (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none)).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 13 x.aliceBaseKey).length ≤ (encStateUnderExtras x st).length ∧
      (msgField 14 (if st.pendingPreKey then x.kyber.map encPendingKyberX else none)).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 15 st.pqRatchetState).length ≤ (encStateUnderExtras x st).length := by
    unfold encStateUnderExtras
    simp only [List.length_append]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h2_lt : st.localIdentity.serialize.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.1 hsess_lt) h64_pos
  have h3_lt : ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []).length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.1 hsess_lt) h64_pos
  have h4_lt : (keyToBytes32 st.rootKey).length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.1 hsess_lt) h64_pos
  have h13_lt : x.aliceBaseKey.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.2.2.2.2.1 hsess_lt) h64_pos
  have h15_lt : st.pqRatchetState.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.2.2.2.2.2.2 hsess_lt) h64_pos
  have h6_lt : ∀ sc, st.senderChain = some sc → (encSenderChain sc).length < 2 ^ 64 := by
    intro sc hsc
    have h6 := hrparts.2.2.2.1
    simp only [hsc, Option.map_some, msgField] at h6
    have hge := lenField_length_ge 6 (encSenderChain sc)
    omega
  have h7_lt : ∀ rc ∈ st.receiverChains, (encReceiverChain rc).length < 2 ^ 64 := by
    intro rc hrc
    have h1 := lenField_length_ge 7 (encReceiverChain rc)
    have h2 := mem_flatten_length_le (fun c => lenField 7 (encReceiverChain c)) hrc
    have h7 := hrparts.2.2.2.2.1
    omega
  have h9_lt : st.pendingPreKey = true → (encPendingPreKeyX x.pending).length < 2 ^ 64 := by
    intro hppk
    have h9 := hrparts.2.2.2.2.2.1
    simp only [hppk, ↓reduceIte, msgField] at h9
    have hge := lenField_length_ge 9 (encPendingPreKeyX x.pending)
    omega
  have h14_lt : st.pendingPreKey = true → ∀ v, x.kyber.map encPendingKyberX = some v → v.length < 2 ^ 64 := by
    intro hppk v hv
    have h14 := hrparts.2.2.2.2.2.2.2.1
    simp only [hppk, ↓reduceIte, hv, msgField] at h14
    have hge := lenField_length_ge 14 v
    omega
  unfold sessionSenderChainKey
  have hjoin : ∀ {α : Type} {o : Option (Option α)} {a : Option α},
      o = some a → o.join = a := fun ho => by rw [ho]; rfl
  refine hjoin ?_
  have hencRec : msgField 1 (some (encStateUnderExtras x st)) =
      lenField 1 (encStateUnderExtras x st) ++ [] := by simp [msgField]
  rw [hencRec]
  refine (loopsTo_lenField 1 (by decide) (by decide) ?_ (loopsTo_nil _ _)) _ (Nat.le_refl _)
  simp only [mergeRecordCkField]
  refine option_bind_eq_some (mergeBytes_encode (encStateUnderExtras x st) [] hsess_lt) ?_
  dsimp only
  refine option_map_eq_some ?_ rfl
  have hencSt : encStateUnderExtras x st =
      uint32Field 1 st.sessionVersion ++
      (bytesField 2 st.localIdentity.serialize ++
      (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []) ++
      (bytesField 4 (keyToBytes32 st.rootKey) ++
      (uint32Field 5 st.previousCounter ++
      (msgField 6 (st.senderChain.map encSenderChain) ++
      ((st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten ++
      (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none) ++
      (uint32Field 10 x.remoteRegistrationId ++
      (uint32Field 11 x.localRegistrationId ++
      (bytesField 13 x.aliceBaseKey ++
      (msgField 14 (if st.pendingPreKey then x.kyber.map encPendingKyberX else none) ++
      (bytesField 15 st.pqRatchetState ++ [])))))))))))) := by
    simp only [encStateUnderExtras, List.append_assoc, List.append_nil]
  rw [hencSt]
  set out := st.senderChain.map (fun sc => keyToBytes32 sc.chainKey.key)
  refine (?_ : LoopsTo mergeSessionCkField none _ out) _ (Nat.le_refl _)
  refine loopsTo_uint32Field_id 1 (by decide) (by decide)
    (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
  refine loopsTo_bytesField_id 2 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h2_lt) rfl) ?_
  refine loopsTo_bytesField_id 3 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h3_lt) rfl) ?_
  refine loopsTo_bytesField_id 4 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h4_lt) rfl) ?_
  refine loopsTo_uint32Field_id 5 (by decide) (by decide)
    (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
  refine loopsTo_msgField_step 6 (by decide) (by decide)
    (m' := out)
    (fun v hv => by
      cases hsc : st.senderChain with
      | none => simp [hsc] at hv
      | some sc =>
        simp only [hsc, Option.map_some, Option.some.injEq] at hv
        subst hv
        simp only [mergeSessionCkField]
        refine option_bind_eq_some (mergeBytes_encode (encSenderChain sc) _ (h6_lt sc hsc)) ?_
        exact option_map_eq_some (decode_encSenderChain sc (h6_lt sc hsc)) (by simp [out, hsc]))
    (fun hnone => by
      cases hsc : st.senderChain with
      | none => simp [out, hsc]
      | some sc => simp [hsc] at hnone) ?_
  refine loopsTo_receiverChains_id st.receiverChains h7_lt ?_
  cases hppk : st.pendingPreKey
  · simp only [Bool.false_eq_true, ↓reduceIte, msgField, List.nil_append]
    refine loopsTo_uint32Field_id 10 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_uint32Field_id 11 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_bytesField_id 13 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ _ h13_lt) rfl) ?_
    refine loopsTo_bytesField_id 15 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ [] h15_lt) rfl)
      (loopsTo_nil _ _)
  · simp only [↓reduceIte, msgField]
    refine loopsTo_lenField 9 (by decide) (by decide)
      (option_map_eq_some (mergeBytes_encode _ _ (h9_lt hppk)) rfl) ?_
    refine loopsTo_uint32Field_id 10 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_uint32Field_id 11 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_bytesField_id 13 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ _ h13_lt) rfl) ?_
    refine loopsTo_msgField_step 14 (by decide) (by decide)
      (m' := out)
      (fun v hv => option_map_eq_some (mergeBytes_encode _ _ (h14_lt hppk v hv)) rfl)
      (fun _ => rfl) ?_
    refine loopsTo_bytesField_id 15 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ [] h15_lt) rfl)
      (loopsTo_nil _ _)

/-! ## Vacuous `RealHooksAgreeOnInput dhRatchetHooks0` on Bob's Mutated Call 3 Input -/

/-- Session path of Bob's peer (Alice) inside Bob's CLI directory. -/
@[expose] def bobSessPath : String :=
  "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

private theorem not_filesOf_pqSend_eq_some_of_ck0 (st : PqParty) (coins : HwBytes)
    {rec_ : HwBytes}
    (hwf : PqxdhPartyInSpecDomain dhP0 st)
    (hlen : rec_.length < 2 ^ 64)
    (hck : sessionSenderChainKey rec_ = some dhCk0Bytes)
    (hf : filesOf (encodeDir dhP0 st ++ [] ++ [(coinsFile, coins)]) bobSessPath = some rec_) :
    False := by
  rw [List.append_nil] at hf
  have hreg : RegularFileList (encodeDir dhP0 st ++ [(coinsFile, coins)]) :=
    (regularFileList_encodeDir dhP0 st).append (regularFileList_coins coins)
  obtain ⟨f, hmem, hnorm, hval⟩ := mem_of_filesOf_eq_some hreg hf
  have hnormSess : Arm64.normalizePath bobSessPath =
      ["sessions", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] := by decide
  rw [hnormSess] at hnorm
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hdir | rfl
  · unfold encodeDir at hdir
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hdir
    rcases hdir with rfl | rfl | rfl | h | h | h | h | h | h
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h; dsimp only at hnorm
        cases hp2 : st.party <;> (rw [hp2] at hnorm; exact absurd (congrArg List.head? hnorm) (by decide))
    · cases hs : st.session with
      | none => simp [hs] at h
      | some xg =>
        rcases xg with ⟨x, g⟩
        simp only [hs, List.mem_singleton] at h; subst h; dsimp only at hval
        obtain ⟨⟨g₀, hreach, _, hgs⟩, _, _⟩ := hwf.1 x g hs
        have hsc := sessionSenderChainKey_encodeRecordUnderExtras x g (hval ▸ hlen)
        rw [hval, hck] at hsc
        cases hopt : g.session.senderChain with
        | none => simp [hopt] at hsc
        | some sc =>
          simp only [hopt, Option.map_some, Option.some.injEq] at hsc
          exact reachable_senderChain_ne_ck0 hreach sc (by rw [hgs]; exact hopt) hsc.symm
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
        simpa [signedPreKeyFile] using
          normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (oneTimePreKeyFile i) =
          ["one-time-pre-keys", toString i.toNat] := by
        simpa [oneTimePreKeyFile] using
          normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [oneTimeKyberPreKeyFile] using
          normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hn : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [lastResortKyberPreKeyFile] using
            normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        dsimp only at hnorm; rw [hn] at hnorm
        exact absurd (List.cons.inj hnorm).1 (by decide)
      · have hn : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using
            normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        dsimp only at hnorm; rw [hn] at hnorm
        exact absurd (List.cons.inj hnorm).1 (by decide)
  · dsimp only at hnorm
    exact absurd (congrArg List.head? hnorm) (by decide)

/-- Vacuous `RealHooksAgreeOnInput dhRatchetHooks0` for any `send` input whose `bobSessPath`
holds a record shorter than `2^64` bytes with `sender_chain.chain_key.key = dhCk0Bytes`. -/
theorem realHooksAgreeOnInput_of_send_ck0 {i : Inputs} {rec_ : HwBytes}
    (hargv : i.argv.head? = some "send")
    (hfile : filesOf i.files bobSessPath = some rec_)
    (hlen : rec_.length < 2 ^ 64)
    (hck : sessionSenderChainKey rec_ = some dhCk0Bytes) :
    RealHooksAgreeOnInput dhRatchetHooks0 i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st cmd extra coins stdin hwf hcmd heq
    have hhd : i.argv.head? = (pqInputs dhP0 st cmd extra coins stdin).argv.head? :=
      congrArg List.head? heq.1
    rw [hargv] at hhd
    cases cmd with
    | keygen _ _ => simp [pqInputs, CryptoVerification.SignalSession.Cmd.argv] at hhd
    | init _ _ => simp [pqInputs, CryptoVerification.SignalSession.Cmd.argv] at hhd
    | recv _ => simp [pqInputs, CryptoVerification.SignalSession.Cmd.argv] at hhd
    | send peer =>
      subst hcmd
      have hf := (heq.2.2.2 bobSessPath).symm.trans hfile
      exact False.elim (not_filesOf_pqSend_eq_some_of_ck0 st coins hwf hlen hck hf)
  · intro _ st files b t _ _ _ heq
    have hhd := congrArg List.head? heq.1
    rw [hargv] at hhd
    simp [DY.Libsignal.Composed.Refinement.Cli.ElfGuard.pqInitInputsF, pqInputs,
      CryptoVerification.SignalSession.Cmd.argv] at hhd
  · intro st m coins hwf _ heq
    have hf := (heq.2.2.2 bobSessPath).symm.trans hfile
    exact False.elim (not_filesOf_pqSend_eq_some_of_ck0 st coins.toList hwf hlen hck hf)
  · intro st body rc _ _ heq
    have hhd := congrArg List.head? heq.1
    rw [hargv] at hhd
    simp [CryptoVerification.SignalSession.pqRecvInputs, pqInputs,
      CryptoVerification.SignalSession.Cmd.argv] at hhd
  · intro _ st body m rc _ _ _ heq
    have hhd := congrArg List.head? heq.1
    rw [hargv] at hhd
    simp [CryptoVerification.SignalSession.pqRecvInputs, pqInputs,
      CryptoVerification.SignalSession.Cmd.argv] at hhd
  · intro st x g body q rc _ _ _ _ _ heq
    have hhd := congrArg List.head? heq.1
    rw [hargv] at hhd
    simp [CryptoVerification.SignalSession.pqRecvInputs, pqInputs,
      CryptoVerification.SignalSession.Cmd.argv] at hhd

end

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.Call3Unreach
