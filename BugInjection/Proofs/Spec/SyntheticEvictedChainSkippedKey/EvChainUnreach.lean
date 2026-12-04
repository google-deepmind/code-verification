/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux

/-!
# Vacuous `RealHooksAgreeOnInput` for Bob's Mutated Call 24 (6 `receiverChains`)

Scans `RecordStructure` bytes and counts tag-7 `current_session.receiver_chains` entries
(`sessionRecvChainCount`). On any `encodeRecordUnderExtras (fun _ => x) g` shorter than `2^64`,
`sessionRecvChainCount` returns `some g.session.receiverChains.length`.

Every honest `ReachablePqxdhSession W me x g` satisfies `g.session.receiverChains.length ≤ 5`
because `initializeInitiatorSession` produces `1` chain, `initializeRecipientSession` starts at
`0`, `messageEncrypt` leaves `receiverChains` unchanged, and `tryDecryptFromRecord` either leaves
the chain count unchanged (via `List.set`) or evicts to `maxReceiverChains = 5` via
`evictReceiverChains`.

In `synthetic-evicted-chain-skipped-key`, Bob's Call 23 (`bob recv a5`) skips receiver-chain
eviction and writes a 6-chain `SessionStructure` into `bobSessPath`. Therefore no `PqParty` in
`PqxdhPartyInSpecDomain evP0` can match Call 24's input, discharging
`RealHooksAgreeOnInput evictedHooks0` vacuously.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  GhostState Mut OutgoingTripleRatchet RatchetState ReceiverChain SessionState SignalMessage
  TripleRatchet initializeInitiatorSession initializeRecipientSession maxReceiverChains
)
open CryptoVerification.E2E (
  LocalIdentity PEParams ReachablePqxdhSession RecordExtras bytesField encPendingKyberX
  encPendingPreKeyX encReceiverChain encSenderChain encStateUnderExtras encodeRecordUnderExtras
  initiateState lenField msgField pqxdhSessionParams pqxdhSpqrSession recvPrekeyState uint32Field
)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeVarint mergeBytes mergeBytes_encode mergeUint32 mergeUint32_encode
  protoSignalCodec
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
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.Swarm.CREF.Cli (
  mut_exec_bind mut_exec_get mut_exec_liftE mut_exec_modify mut_exec_modifyGet mut_exec_onRatchet
  mut_exec_pure mut_exec_set mut_exec_throw
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- Concrete `PEParams` view of `evictedHooks0`. -/
@[expose] def evP0 : PEParams := ⟨evictedHooks0.C, evictedHooks0.Q⟩

/-- Session path of Bob's peer (Alice) inside Bob's CLI directory. -/
@[expose] def bobSessPath : String :=
  "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

/-- Session path of Alice's peer (Bob) inside Alice's CLI directory. -/
@[expose] def aliceSessPath : String :=
  "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"

/-! ## Minimal Protobuf Scanner Counting `current_session.receiver_chains` (tag 7) -/

@[expose] def mergeSessionRcCountField (acc : Nat) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Nat × HwBytes) :=
  match tag with
  | 1 | 5 | 10 | 11 => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
  | 2 | 3 | 4 | 6 | 9 | 13 | 14 | 15 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | 7 => (mergeBytes wt bs).map fun (_, r) => (acc + 1, r)
  | _ =>
    match wt with
    | .varint => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
    | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc, r)
    | _ => none

@[expose] def mergeRecordRcCountField (acc : Option Nat) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option Nat × HwBytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).bind fun (sessBytes, rest) =>
      (decodeFieldsLoop mergeSessionRcCountField sessBytes.length 0 sessBytes).map
        fun cnt => (some cnt, rest)
  | 2 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | _ => none

/-- Scans a serialized `RecordStructure` and returns `some n` where `n` is the number of tag-7
`receiver_chains` entries in `current_session`. -/
@[expose] def sessionRecvChainCount (bs : HwBytes) : Option Nat :=
  (decodeFieldsLoop mergeRecordRcCountField bs.length none bs).join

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

private theorem loopsTo_msgField_id {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {acc r : M} {ov : Option HwBytes} {rest : HwBytes}
    (hmerge : ∀ v, ov = some v →
      mf acc t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
        some (acc, rest))
    (h : LoopsTo mf acc rest r) :
    LoopsTo mf acc (msgField t ov ++ rest) r := by
  rcases ov with _ | v
  · simpa only [msgField, List.nil_append] using h
  · simpa only [msgField] using loopsTo_lenField t h1 h2 (hmerge v rfl) h

private theorem loopsTo_receiverChains_count (rcs : List ReceiverChain) {acc r : Nat}
    {rest : HwBytes}
    (hlt : ∀ rc ∈ rcs, (encReceiverChain rc).length < 2 ^ 64)
    (h : LoopsTo mergeSessionRcCountField (acc + rcs.length) rest r) :
    LoopsTo mergeSessionRcCountField acc
      ((rcs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest) r := by
  induction rcs generalizing acc with
  | nil => simpa using h
  | cons rc tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    have hrc : (encReceiverChain rc).length < 2 ^ 64 := hlt rc (List.mem_cons.mpr (Or.inl rfl))
    have hstep : acc + (rc :: tl).length = (acc + 1) + tl.length := by
      simp only [List.length_cons]; omega
    rw [hstep] at h
    refine loopsTo_lenField 7 (by decide) (by decide) ?_
      (ih (fun c hc => hlt c (List.mem_cons_of_mem _ hc)) h)
    simp only [mergeSessionRcCountField]
    exact option_map_eq_some (mergeBytes_encode (encReceiverChain rc) _ hrc) rfl

/-- On any `encodeRecordUnderExtras` output shorter than `2^64`, `sessionRecvChainCount` returns
`some g.session.receiverChains.length`. -/
theorem sessionRecvChainCount_encodeRecordUnderExtras (x : RecordExtras) (g : GhostState HwBytes)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 64) :
    sessionRecvChainCount (encodeRecordUnderExtras (fun _ => x) g) =
      some g.session.receiverChains.length := by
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
  have h6_lt : ∀ v, st.senderChain.map encSenderChain = some v → v.length < 2 ^ 64 := by
    intro v hv
    have h6 := hrparts.2.2.2.1
    rw [hv] at h6
    simp only [msgField] at h6
    have hge := lenField_length_ge 6 v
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
  unfold sessionRecvChainCount
  have hjoin : ∀ {α : Type} {o : Option (Option α)} {a : Option α},
      o = some a → o.join = a := fun ho => by rw [ho]; rfl
  refine hjoin ?_
  have hencRec : msgField 1 (some (encStateUnderExtras x st)) =
      lenField 1 (encStateUnderExtras x st) ++ [] := by simp [msgField]
  rw [hencRec]
  refine (loopsTo_lenField 1 (by decide) (by decide) ?_ (loopsTo_nil _ _)) _ (Nat.le_refl _)
  simp only [mergeRecordRcCountField]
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
  refine (?_ : LoopsTo mergeSessionRcCountField 0 _ st.receiverChains.length) _ (Nat.le_refl _)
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
  refine loopsTo_msgField_id 6 (by decide) (by decide)
    (fun v hv => option_map_eq_some (mergeBytes_encode _ _ (h6_lt v hv)) rfl) ?_
  refine loopsTo_receiverChains_count st.receiverChains h7_lt ?_
  rw [Nat.zero_add]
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
    refine loopsTo_msgField_id 14 (by decide) (by decide)
      (fun v hv => option_map_eq_some (mergeBytes_encode _ _ (h14_lt hppk v hv)) rfl) ?_
    refine loopsTo_bytesField_id 15 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ [] h15_lt) rfl)
      (loopsTo_nil _ _)

/-! ## Receiver-Chain Length Invariant (`≤ 5`) on `ReachablePqxdhSession` -/

private theorem evictReceiverChains_length_le (cs : List ReceiverChain) :
    (RatchetState.evictReceiverChains cs).length ≤ 5 := by
  unfold RatchetState.evictReceiverChains maxReceiverChains
  simp only [List.length_drop]
  omega

private theorem takeSkippedKey_length (their : CryptoGames.LibsignalSession.PublicKey)
    (counter : BitVec 32) (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.takeSkippedKey their counter) s = (res, s')) :
    s'.receiverChains.length = s.receiverChains.length := by
  unfold RatchetState.takeSkippedKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c =>
      simp only [hc] at h
      cases hpos : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => simp [hpos] at h; rcases h with ⟨_, rfl⟩; rfl
      | some pos =>
        simp only [hpos] at h
        cases hmk : c.messageKeys[pos]? with
        | none => simp [hmk] at h; rcases h with ⟨_, rfl⟩; rfl
        | some key =>
          simp only [hmk, mut_exec_bind, mut_exec_set, mut_exec_pure, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          simp [List.length_set]

private theorem storeSkippedKey_length (their : CryptoGames.LibsignalSession.PublicKey)
    (key : CryptoGames.LibsignalSession.MessageKeyGenerator) (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.storeSkippedKey their key) s = (res, s')) :
    s'.receiverChains.length = s.receiverChains.length := by
  unfold RatchetState.storeSkippedKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c =>
      simp only [hc, mut_exec_set, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp [List.length_set]

private theorem setReceiverChainKey_length (their : CryptoGames.LibsignalSession.PublicKey)
    (ck : CryptoGames.LibsignalSession.ChainKey) (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.setReceiverChainKey their ck) s = (res, s')) :
    s'.receiverChains.length = s.receiverChains.length := by
  unfold RatchetState.setReceiverChainKey at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hidx : s.findReceiverChainIndex their with
  | none => simp [hidx] at h; rcases h with ⟨_, rfl⟩; rfl
  | some idx =>
    simp only [hidx] at h
    cases hc : s.receiverChains[idx]? with
    | none => simp [hc] at h; rcases h with ⟨_, rfl⟩; rfl
    | some c =>
      simp only [hc, mut_exec_set, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp [List.length_set]

private theorem advanceChain_length (F : CryptoGames.LibsignalSession.ShaCompress)
    (their : CryptoGames.LibsignalSession.PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : CryptoGames.LibsignalSession.ChainKey) (s s' : RatchetState) (res),
      Mut.exec (RatchetState.advanceChain F their counter fuel ck) s = (res, s') →
      s'.receiverChains.length = s.receiverChains.length
  | 0, _, _, _, _, h => by
    unfold RatchetState.advanceChain at h
    simp only [mut_exec_pure, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; rfl
  | fuel + 1, ck, s, s', res, h => by
    unfold RatchetState.advanceChain at h
    split_ifs at h with hlt
    · simp only [mut_exec_bind] at h
      rcases hst : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) s with ⟨r1, s1⟩
      have hlen1 := storeSkippedKey_length their (ck.messageKeys F) s s1 r1 hst
      rw [hst] at h
      cases r1 with
      | error e =>
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact hlen1
      | ok _ =>
        simp only [mut_exec_liftE] at h
        cases hnk : ck.nextChainKey F with
        | error e =>
          rw [hnk] at h; simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact hlen1
        | ok ck' =>
          rw [hnk] at h
          exact (advanceChain_length F their counter fuel ck' s1 s' res h).trans hlen1
    · simp only [mut_exec_pure, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; rfl

private theorem consumeMessageKey_length (F : CryptoGames.LibsignalSession.ShaCompress)
    (their : CryptoGames.LibsignalSession.PublicKey) (ck : CryptoGames.LibsignalSession.ChainKey)
    (counter : BitVec 32) (msgType : CryptoGames.LibsignalSession.MessageType)
    (s s' : RatchetState) (res)
    (h : Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) s = (res, s')) :
    s'.receiverChains.length = s.receiverChains.length := by
  unfold RatchetState.consumeMessageKey at h
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
    rcases htk : Mut.exec (RatchetState.takeSkippedKey their counter) s with ⟨r1, s1⟩
    have hlen1 := takeSkippedKey_length their counter s s1 r1 htk
    rw [htk] at h
    cases r1 with
    | error e =>
      simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen1
    | ok okv =>
      cases okv with
      | none =>
        injection h with _ hs; subst hs; exact hlen1
      | some k => simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen1
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h
    by_cases hj : s.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte] at h; injection h with _ hs; subst hs; rfl
    · simp only [hj, ↓reduceIte, mut_exec_bind] at h
      rcases hadv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) s
        with ⟨r1, s1⟩
      have hlen1 := advanceChain_length F their counter (counter - ck.index).toNat ck s s1 r1 hadv
      rw [hadv] at h
      cases r1 with
      | error e => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen1
      | ok ck1 =>
        simp only [mut_exec_liftE] at h
        cases hnk : ck1.nextChainKey F with
        | error e => rw [hnk] at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen1
        | ok ck2 =>
          rw [hnk] at h; dsimp only at h
          rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) s1 with ⟨r2, s2⟩
          have hlen2 := setReceiverChainKey_length their ck2 s1 s2 r2 hset
          rw [hset] at h
          cases r2 with
          | error e => simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen2.trans hlen1
          | ok _ => simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlen2.trans hlen1

private theorem dhRatchetStep_length_le (C : CryptoGames.LibsignalSession.Crypto)
    (their : CryptoGames.LibsignalSession.PublicKey) (coins : BitVec 256)
    (s s' : RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (h : Mut.exec (RatchetState.dhRatchetStep C their coins) s = (.ok ck, s')) :
    s'.receiverChains.length ≤ 5 := by
  unfold RatchetState.dhRatchetStep at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hsc : s.senderChain with
  | none => simp [hsc] at h
  | some sc =>
    simp only [hsc, RatchetState.takeRootKey, mut_exec_bind, mut_exec_modifyGet, mut_exec_liftE] at h
    cases hrc1 : CryptoGames.LibsignalSession.rootCreateChain C s.rootKey their sc.ratchetKey.privateKey with
    | error e => simp [hrc1] at h
    | ok p1 =>
      rcases p1 with ⟨rk1, rck⟩
      simp only [hrc1] at h
      cases hrc2 : CryptoGames.LibsignalSession.rootCreateChain C rk1 their
          (CryptoGames.LibsignalSession.KeyPair.generate C coins).privateKey with
      | error e => simp [hrc2] at h
      | ok p2 =>
        rcases p2 with ⟨rk2, sck⟩
        simp only [hrc2, mut_exec_modify, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact evictReceiverChains_length_le _

private theorem ensureReceiverChain_length_le (C : CryptoGames.LibsignalSession.Crypto)
    (their : CryptoGames.LibsignalSession.PublicKey) (coins : BitVec 256)
    (s s' : RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (hle : s.receiverChains.length ≤ 5)
    (h : Mut.exec (RatchetState.ensureReceiverChain C their coins) s = (.ok ck, s')) :
    s'.receiverChains.length ≤ 5 := by
  unfold RatchetState.ensureReceiverChain at h
  simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE] at h
  cases hfind : s.findReceiverChainKey their with
  | error e => simp [hfind] at h
  | ok ock =>
    simp only [hfind] at h
    cases ock with
    | some ck0 =>
      simp only [mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hle
    | none =>
      exact dhRatchetStep_length_le C their coins s s' ck h

private theorem tryDecryptFromRecord_length_le {W : PEParams}
    {expected : Option HwBytes} {msg : SignalMessage}
    {msgType : CryptoGames.LibsignalSession.MessageType} {rc : BitVec 256}
    {s s' : SessionState HwBytes} {pt : HwBytes}
    (hle : s.receiverChains.length ≤ 5)
    (hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) expected msg msgType rc s =
      (.ok pt, s')) :
    s'.receiverChains.length ≤ 5 := by
  unfold SessionState.tryDecryptFromRecord at hd
  split_ifs at hd
  · nomatch hd
  · rcases hws : Mut.exec (SessionState.tryDecryptWithState W.C (pqxdhSpqrSession W) expected msg
        msgType rc) s with ⟨r, updated⟩
    rw [hws] at hd
    cases r with
    | error _ => nomatch hd
    | ok _ =>
      injection hd with _ hs'; subst hs'
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hws
      cases hrem : s.remoteIdentity with
      | none => simp [hrem] at hws
      | some rem =>
        simp only [hrem, mut_exec_bind, mut_exec_modifyGet, mut_exec_get, mut_exec_pure] at hws
        rcases htr : Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) expected msg msgType rc)
            ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩,
              s.pqRatchetState, s.localIdentity, rem⟩ with ⟨r2, tr'⟩
        rw [htr] at hws
        cases r2 with
        | error _ => simp at hws
        | ok _ =>
          simp only [mut_exec_liftE, mut_exec_modify, Prod.mk.injEq,
            Except.ok.injEq] at hws
          rcases hws with ⟨_, rfl⟩
          dsimp only [TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
          unfold TripleRatchet.decrypt at htr
          simp only [mut_exec_onRatchet, mut_exec_bind, mut_exec_get] at htr
          rcases hens : Mut.exec (RatchetState.ensureReceiverChain W.C msg.senderRatchetKey rc)
              ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
                CryptoGames.LibsignalSession.maxForwardJumps⟩ with ⟨rE, rs1⟩
          rw [hens] at htr
          cases rE with
          | error _ => simp at htr
          | ok ck =>
            dsimp only at htr
            have hle1 : rs1.receiverChains.length ≤ 5 :=
              ensureReceiverChain_length_le W.C msg.senderRatchetKey rc _ rs1 ck hle hens
            rcases hcmk : Mut.exec (RatchetState.consumeMessageKey W.C.F msg.senderRatchetKey ck
                msg.counter msgType) rs1 with ⟨rC, rs2⟩
            rw [hcmk] at htr
            cases rC with
            | error _ => simp at htr
            | ok mkg =>
              dsimp only at htr
              have hlen2 : rs2.receiverChains.length = rs1.receiverChains.length :=
                consumeMessageKey_length W.C.F msg.senderRatchetKey ck msg.counter msgType rs1 rs2
                  (.ok mkg) hcmk
              split_ifs at htr
              · simp at htr
              · cases hsp : (pqxdhSpqrSession W).recv s.pqRatchetState msg.pqRatchet with
                | error b => cases b <;> simp [hsp] at htr
                | ok pqr =>
                  simp only [hsp, mut_exec_pure, mut_exec_bind] at htr
                  split_ifs at htr
                  · simp at htr
                  · split at htr
                    · simp only [mut_exec_bind, mut_exec_modify, mut_exec_pure,
                        Prod.mk.injEq, Except.ok.injEq] at htr
                      rcases htr with ⟨_, rfl⟩
                      dsimp only
                      omega
                    · simp at htr

/-- Every honest `ReachablePqxdhSession W me x g` has at most `5` receiver chains. -/
theorem reachable_receiverChains_le_five {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hr : ReachablePqxdhSession W me x g) :
    g.session.receiverChains.length ≤ 5 := by
  induction hr with
  | initiate X P me b t x g h =>
    unfold initiateState at h
    rcases hinit : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
        (CryptoVerification.E2E.initiateInput W me b t) with _ | ⟨dk, hdr⟩
    · simp [hinit] at h
    · rw [hinit] at h; dsimp only at h
      split at h
      · nomatch h
      · rename_i s his
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        unfold initializeInitiatorSession at his
        dsimp only [Bind.bind, Except.bind, pure, Except.pure] at his
        split at his
        · nomatch his
        · injection his with hsEq; subst hsEq
          simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
            SessionState.addReceiverChain, SessionState.new, maxReceiverChains]
  | recvPrekey X P me k m rc x g pt h =>
    unfold recvPrekeyState at h
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
    · simp [htf] at h
    · rw [htf] at h; dsimp only at h
      split_ifs at h
      · simp at h
      · split at h
        · nomatch h
        · rename_i dk hacc
          rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) _ inner .preKey rc _
            with ⟨r, st⟩
          rw [hd] at h
          cases r with
          | error e => cases e <;> simp at h
          | ok pt' =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            have h0 : (initializeRecipientSession (pqxdhSpqrSession W)
                ⟨(CryptoVerification.E2E.keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
                (CryptoVerification.E2E.keyPairOf W.C k.spkPriv)
                (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
                (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
                (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))).receiverChains.length ≤ 5 := by
              simp [initializeRecipientSession, SessionState.setSenderChain, SessionState.new]
            exact tryDecryptFromRecord_length_le h0 hd
  | @send me_s x_s g_s m r _ _ ih =>
    rw [CryptoVerification.E2E.Record.send_eq_afterSend]
    have hEncEq : SessionState.messageEncrypt (pqxdhSessionParams W).C (pqxdhSessionParams W).codec
        (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session =
      SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session := rfl
    rw [hEncEq]
    rcases hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).sendAddrs g_s.party) m r g_s.session with ⟨rM, s'⟩
    cases rM with
    | error _ => exact ih
    | ok _ =>
      change s'.receiverChains.length ≤ 5
      unfold SessionState.messageEncrypt at hm
      rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState g_s.session with ⟨rF, taken⟩
      rw [hfrom] at hm
      cases rF with
      | error _ => simp at hm
      | ok o =>
        have hrc_taken : taken.receiverChains = g_s.session.receiverChains := by
          unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hfrom
          cases hsc : g_s.session.senderChain with
          | none => simp [hsc] at hfrom
          | some sc =>
            simp only [hsc, mut_exec_bind, mut_exec_get, mut_exec_modifyGet] at hfrom
            split_ifs at hfrom
            · simp at hfrom
            · cases hrem : g_s.session.remoteIdentity with
              | none => simp [hrem] at hfrom
              | some rem =>
                simp only [hrem, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at hfrom
                rcases hfrom with ⟨_, rfl⟩; rfl
        rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt W.C protoSignalCodec (pqxdhSpqrSession W)
            m (g_s.session.encryptAddresses ((pqxdhSessionParams W).sendAddrs g_s.party)) r) o
          with ⟨rE, o'⟩
        dsimp only at hm
        rw [henc] at hm
        cases rE with
        | error _ => simp at hm
        | ok _ =>
          injection hm with _ hs'; subst hs'
          dsimp only [OutgoingTripleRatchet.applyToSessionState]
          rw [hrc_taken]
          exact ih
  | @recv me_r x_r g_r g_r' c rc res _ _ hrec ih =>
    rcases res with ⟨_, _, _⟩
    rw [CryptoVerification.E2E.Record.receive_eq_afterRecv] at hrec
    have hCodec : (pqxdhSessionParams W).codec = protoSignalCodec := rfl
    have hC : (pqxdhSessionParams W).C = W.C := rfl
    have hSpqr : (pqxdhSessionParams W).spqr = pqxdhSpqrSession W := rfl
    rw [hCodec, hC, hSpqr] at hrec
    rcases htf : SignalMessage.tryFrom protoSignalCodec c with _ | msg
    · rw [htf] at hrec; nomatch hrec
    · rw [htf] at hrec; dsimp only at hrec
      rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).expectedAddrs g_r.party) msg .whisper rc g_r.session with ⟨rD, s'⟩
      rw [hd] at hrec
      cases rD with
      | error _ => simp at hrec
      | ok pt' =>
        simp only [Option.some.injEq] at hrec
        rcases hrec with ⟨rfl, _, _, _⟩
        exact tryDecryptFromRecord_length_le ih hd

/-! ## Vacuous `RealHooksAgreeOnInput evictedHooks0` on Non-`init` Inputs Holding 6 Receiver Chains -/

private theorem not_filesOf_pqInputs_eq_some_of_sixRecvChains_at (st : PqParty) (coins : HwBytes)
    {sessPath : String} {sessFile : String} {rec_ : HwBytes}
    (hnormSess : Arm64.normalizePath sessPath = ["sessions", sessFile])
    (hdom : PqxdhPartyInSpecDomain evP0 st)
    (hlen : rec_.length < 2 ^ 64)
    (hcnt : sessionRecvChainCount rec_ = some 6)
    (hf : filesOf (encodeDir evP0 st ++ [] ++ [(coinsFile, coins)]) sessPath = some rec_) :
    False := by
  rw [List.append_nil] at hf
  have hreg : RegularFileList (encodeDir evP0 st ++ [(coinsFile, coins)]) :=
    (regularFileList_encodeDir evP0 st).append (regularFileList_coins coins)
  obtain ⟨f, hmem, hnorm, hval⟩ := mem_of_filesOf_eq_some hreg hf
  rw [hnormSess] at hnorm
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hdir | rfl
  · unfold encodeDir at hdir
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hdir
    rcases hdir with rfl | rfl | rfl | h | h | h | h | h | h
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by change _ ≠ some "sessions"; decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by change _ ≠ some "sessions"; decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by change _ ≠ some "sessions"; decide)
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h; dsimp only at hnorm
        cases hp2 : st.party <;> (rw [hp2] at hnorm; exact absurd (congrArg List.head? hnorm) (by change _ ≠ some "sessions"; decide))
    · cases hs : st.session with
      | none => simp [hs] at h
      | some xg =>
        rcases xg with ⟨x, g⟩
        simp only [hs, List.mem_singleton] at h; subst h; dsimp only at hval
        obtain ⟨⟨g₀, hreach, _, hgs⟩, _, _⟩ := hdom.1 x g hs
        have hle : g.session.receiverChains.length ≤ 5 := by
          rw [← hgs]
          exact reachable_receiverChains_le_five hreach
        have hcount := sessionRecvChainCount_encodeRecordUnderExtras x g (hval ▸ hlen)
        rw [hval, hcnt] at hcount
        injection hcount with heq
        omega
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
    exact absurd (congrArg List.head? hnorm) (by change _ ≠ some "sessions"; decide)

/-- General vacuous `RealHooksAgreeOnInput evictedHooks0` for any non-`init` input whose session
file at `sessPath` (normalizing to `["sessions", sessFile]`) holds a record shorter than `2^64`
bytes with `6` `receiver_chains` entries. -/
theorem realHooksAgreeOnInput_of_nonInit_sixRecvChains_at {i : Inputs}
    {sessPath sessFile : String} {rec_ : HwBytes}
    (hnormSess : Arm64.normalizePath sessPath = ["sessions", sessFile])
    (hne_init : i.argv.head? ≠ some "init")
    (hfile : filesOf i.files sessPath = some rec_)
    (hlen : rec_.length < 2 ^ 64)
    (hcnt : sessionRecvChainCount rec_ = some 6) :
    RealHooksAgreeOnInput evictedHooks0 i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st cmd extra coins stdin hdom hcmd heq
    cases cmd with
    | init _ _ =>
      have hhd := congrArg List.head? heq.1
      simp [pqInputs, CryptoVerification.SignalSession.Cmd.argv] at hhd
      exact False.elim (hne_init hhd)
    | send _ =>
      subst hcmd
      exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st coins hnormSess hdom hlen hcnt
        ((heq.2.2.2 sessPath).symm.trans hfile))
    | recv _ | keygen _ _ =>
      subst hcmd
      exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st coins hnormSess hdom hlen hcnt
        ((heq.2.2.2 sessPath).symm.trans hfile))
  · intro _ st files b t _ _ _ heq
    have hhd := congrArg List.head? heq.1
    simp [DY.Libsignal.Composed.Refinement.Cli.ElfGuard.pqInitInputsF, pqInputs,
      CryptoVerification.SignalSession.Cmd.argv] at hhd
    exact False.elim (hne_init hhd)
  · intro st m coins hdom _ heq
    exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st coins.toList hnormSess hdom hlen hcnt
      ((heq.2.2.2 sessPath).symm.trans hfile))
  · intro st body rc hdom _ heq
    exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st (keyToBytes32 rc) hnormSess hdom hlen
      hcnt ((heq.2.2.2 sessPath).symm.trans hfile))
  · intro _ st body m rc hdom _ _ heq
    exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st (keyToBytes32 rc) hnormSess hdom hlen
      hcnt ((heq.2.2.2 sessPath).symm.trans hfile))
  · intro st x g body q rc hdom _ _ _ _ heq
    exact False.elim (not_filesOf_pqInputs_eq_some_of_sixRecvChains_at st (keyToBytes32 rc) hnormSess hdom hlen
      hcnt ((heq.2.2.2 sessPath).symm.trans hfile))

/-- Vacuous `RealHooksAgreeOnInput evictedHooks0` for Bob's Call 24 (`bobSessPath` has 6 chains). -/
theorem realHooksAgreeOnInput_of_nonInit_sixRecvChains {i : Inputs} {rec_ : HwBytes}
    (hne_init : i.argv.head? ≠ some "init")
    (hfile : filesOf i.files bobSessPath = some rec_)
    (hlen : rec_.length < 2 ^ 64)
    (hcnt : sessionRecvChainCount rec_ = some 6) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  realHooksAgreeOnInput_of_nonInit_sixRecvChains_at
    (sessFile := "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1") (by decide) hne_init hfile hlen hcnt

/-- Alias for Bob's Call 24 (`bobSessPath` has 6 chains). -/
theorem realHooksAgreeOnInput_of_nonInit_sixRecvChains_bob {i : Inputs} {rec_ : HwBytes}
    (hne_init : i.argv.head? ≠ some "init")
    (hfile : filesOf i.files bobSessPath = some rec_)
    (hlen : rec_.length < 2 ^ 64)
    (hcnt : sessionRecvChainCount rec_ = some 6) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  realHooksAgreeOnInput_of_nonInit_sixRecvChains hne_init hfile hlen hcnt

/-- Vacuous `RealHooksAgreeOnInput evictedHooks0` for Alice's Call 22 (`aliceSessPath` has 6 chains). -/
theorem realHooksAgreeOnInput_of_nonInit_sixRecvChains_alice {i : Inputs} {rec_ : HwBytes}
    (hne_init : i.argv.head? ≠ some "init")
    (hfile : filesOf i.files aliceSessPath = some rec_)
    (hlen : rec_.length < 2 ^ 64)
    (hcnt : sessionRecvChainCount rec_ = some 6) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  realHooksAgreeOnInput_of_nonInit_sixRecvChains_at
    (sessFile := "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1") (by decide) hne_init hfile hlen hcnt

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach
