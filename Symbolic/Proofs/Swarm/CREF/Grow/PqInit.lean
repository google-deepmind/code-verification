/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Grow.Defs
public import Symbolic.Proofs.Swarm.CREF.Initiate.Is1aRunPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.StateSizePure
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.Chain
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.Prims
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State

/-!
# `SpqrOooBounded` and Encoding Equations for Initial SPQR States

Identifies `spqrInitOf` on `.a2b` and `.b2a` with `PqRatchetState.encodeRaw (is1StateRaw F d k)`
and proves `SpqrOooBounded` for encoded `is1StateRaw` states via protobuf wire-decoding roundtrip
lemmas when `chain = none`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Grow

open CryptoVerification
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Prost.MessageMerge CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Swarm.CREF (is1StateRaw is1StateRaw_encodeRaw_length_lt)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrInitOf)

@[simp] private theorem pure_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) :
    (pure x >>= f) = f x := rfl
@[simp] private theorem ok_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

/-! ## `spqrInitOf` equations with `is1StateRaw` -/

set_option maxRecDepth 8000 in
theorem spqrInitOf_a2b_eq_is1StateRaw (i : ExternInterpretation) (k : Bytes) :
    spqrInitOf i k [0#8] =
      PqRatchetState.encodeRaw (is1StateRaw (sha256CompressFunction i) .a2b k) := by
  rfl

set_option maxRecDepth 8000 in
theorem spqrInitOf_b2a_eq_is1StateRaw (i : ExternInterpretation) (k : Bytes) :
    spqrInitOf i k [1#8] =
      PqRatchetState.encodeRaw (is1StateRaw (sha256CompressFunction i) .b2a k) := by
  rfl

/-! ## Protobuf roundtrip helpers for `chain = none` -/

private theorem pqi_decodeVarintAux_encodeVarintAux (k : Nat) :
    ∀ (i : Nat) (acc w : BitVec 64) (rest : Bytes),
      i + k = 10 → 0 < k → w.toNat < 2 ^ (7 * k - 6) →
      Proto.decodeVarintAux k i acc (Proto.encodeVarintAux k w ++ rest) =
        .ok (acc ||| (w <<< (i * 7)), rest) :=
  _root_.Symbolic.Swarm.TRREF.GrowthOoo.decodeVarintAux_encodeVarintAux k

private theorem pqi_decodeVarint_encodeVarint_append (v : BitVec 64) (rest : Bytes) :
    Proto.decodeVarint (Proto.encodeVarint v ++ rest) = .ok (v, rest) := by
  have h := pqi_decodeVarintAux_encodeVarintAux 10 0 0#64 v rest (by omega) (by omega)
    (by have := v.isLt; simpa using this)
  simpa [Proto.decodeVarint, Proto.encodeVarint] using h

private theorem pqi_encodeVarint_ne_nil (v : BitVec 64) : Proto.encodeVarint v ≠ [] := by
  unfold Proto.encodeVarint Proto.encodeVarintAux; split <;> simp

private theorem pqi_encodeKey_ne_nil (tag : BitVec 32) (wt : Proto.WireType) :
    Proto.encodeKey tag wt ≠ [] := pqi_encodeVarint_ne_nil _

private theorem pqi_decodeKey_encodeKey_append (tag : BitVec 32) (wt : Proto.WireType) (rest : Bytes)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) :
    Proto.decodeKey (Proto.encodeKey tag wt ++ rest) = .ok ((tag, wt), rest) :=
  _root_.Symbolic.Swarm.TRREF.GrowthOoo.decodeKey_encodeKey_append tag wt rest h1 h2

private theorem pqi_takeExact_append (v rest : Bytes) :
    Proto.takeExact v.length (v ++ rest) = .ok (v, rest) := by
  rw [takeExact_eq_take_drop]; simp

private theorem pqi_mergeMessage_encodeMessage_append {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (encodeRaw : M → Bytes) (m0 sub : M) (rest : Bytes) (depth' : Nat)
    (hsub : (encodeRaw sub).length < 2 ^ 64) :
    Proto.mergeMessage mergeField .lengthDelimited m0
      (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++ (encodeRaw sub ++ rest))
      (depth' + 1) =
    (do
      let m' ← Proto.mergeFieldsLoop mergeField (encodeRaw sub).length m0 (encodeRaw sub) depth'
      .ok (m', rest)) := by
  unfold Proto.mergeMessage Proto.checkWireType
  have hl : (BitVec.ofNat 64 (encodeRaw sub).length).toNat = (encodeRaw sub).length := by
    rw [BitVec.toNat_ofNat]; omega
  simp [pqi_decodeVarint_encodeVarint_append, hl, pqi_takeExact_append, Bind.bind, Except.bind]

private theorem pqi_mergeFieldsLoop_nil {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (fuel : Nat) (m : M) (depth : Nat) :
    Proto.mergeFieldsLoop mergeField fuel m [] depth = .ok m := by
  cases fuel <;> rfl

private theorem pqi_mergeFieldsLoop_encodeKey_step {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (m : M) (tag : BitVec 32) (wt : Proto.WireType) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeKey tag wt ++ rest).length
      m (Proto.encodeKey tag wt ++ rest) depth =
    (do
      let (m', rest') ← mergeField m tag wt rest depth
      Proto.mergeFieldsLoop mergeField rest'.length m' rest' depth) := by
  have hdk := pqi_decodeKey_encodeKey_append tag wt rest h1 h2
  rcases hmf_res : mergeField m tag wt rest depth with e | ⟨m', rest'⟩
  · obtain ⟨b, tl, hcons⟩ := List.exists_cons_of_ne_nil
      (List.append_ne_nil_of_left_ne_nil (pqi_encodeKey_ne_nil tag wt) rest)
    rw [hcons] at hdk ⊢
    simp [Proto.mergeFieldsLoop, hdk, hmf_res, Bind.bind, Except.bind]
  · exact (mergeFieldsLoop_step_of_ok hmf m m' depth hdk hmf_res).2

private theorem pqi_mergeFieldsLoop_encodeMessage {M S : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (subMergeField : S → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (S × Bytes))
    (encodeRaw : S → Bytes) (upd : M → S → M) (m : M) (s0 sub : S) (tag : BitVec 32)
    (rest : Bytes) (depth' : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hsub : (encodeRaw sub).length < 2 ^ 64)
    (hfield : ∀ bs, mergeField m tag .lengthDelimited bs (depth' + 1) =
      (do
        let (s', bs') ← Proto.mergeMessage subMergeField .lengthDelimited s0 bs (depth' + 1)
        .ok (upd m s', bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeMessage encodeRaw tag sub ++ rest).length
      m (Proto.encodeMessage encodeRaw tag sub ++ rest) (depth' + 1) =
    (do
      let s' ← Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length s0 (encodeRaw sub) depth'
      Proto.mergeFieldsLoop mergeField rest.length (upd m s') rest (depth' + 1)) := by
  unfold Proto.encodeMessage; simp only [List.append_assoc]
  rw [pqi_mergeFieldsLoop_encodeKey_step hmf m tag .lengthDelimited
        (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++ (encodeRaw sub ++ rest))
        (depth' + 1) h1 h2,
      hfield, pqi_mergeMessage_encodeMessage_append subMergeField encodeRaw s0 sub rest depth' hsub]
  rcases Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length s0 (encodeRaw sub) depth' <;> rfl

private def pqi_encodeOptInner : Option PqRatchetState.Inner → Bytes
  | none => []
  | some i => PqRatchetState.Inner.encode i

private theorem pqi_pqRatchetState_step_tag1 (m0 : PqRatchetState)
    (opt : Option VersionNegotiationPB) (rest : Bytes) (d : Nat)
    (hm0 : m0.versionNegotiation = none)
    (hlen : (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest).length < 2 ^ 64)
    (hd : 1 ≤ d) :
    Proto.mergeFieldsLoop PqRatchetState.mergeField
      (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest).length
      m0 (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest) (d + 1) =
    Proto.mergeFieldsLoop PqRatchetState.mergeField
      rest.length { m0 with versionNegotiation := opt } rest (d + 1) :=
  _root_.Symbolic.Swarm.TRREF.GrowthOoo.pqRatchetState_step_tag1 m0 opt rest d hm0 hlen hd

private theorem pqi_pqRatchetState_step_tag3 (m1 st : PqRatchetState)
    (optInner : Option PqRatchetState.Inner) (d : Nat)
    (hlen : (pqi_encodeOptInner optInner).length < 2 ^ 64)
    (hloop : Proto.mergeFieldsLoop PqRatchetState.mergeField
      (pqi_encodeOptInner optInner).length m1 (pqi_encodeOptInner optInner) (d + 1) = .ok st) :
    st.versionNegotiation = m1.versionNegotiation ∧ st.chain = m1.chain := by
  cases optInner with
  | none =>
    dsimp only [pqi_encodeOptInner] at hloop
    rw [pqi_mergeFieldsLoop_nil] at hloop
    injection hloop with hst; subst hst; exact ⟨rfl, rfl⟩
  | some inner =>
    cases inner with
    | v1 v =>
      dsimp only [pqi_encodeOptInner, PqRatchetState.Inner.encode] at hlen hloop
      have hv_len : (V1State.encodeRaw v).length < 2 ^ 64 := by
        unfold Proto.encodeMessage at hlen; simp only [List.length_append] at hlen; omega
      rw [← List.append_nil (Proto.encodeMessage V1State.encodeRaw 3#32 v)] at hloop
      rcases m1 with ⟨vn1, ch1, _ | ⟨⟨v0⟩⟩⟩
      · rw [pqi_mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
              V1State.mergeField V1State.encodeRaw
              (fun m v' => { m with inner := some (.v1 v') })
              ⟨vn1, ch1, none⟩ default v 3#32 [] d
              (by decide) (by decide) hv_len
              (by intro bs; simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge])] at hloop
        rcases hv_loop : Proto.mergeFieldsLoop V1State.mergeField
            (V1State.encodeRaw v).length default (V1State.encodeRaw v) d with e | v'
        · rw [hv_loop] at hloop; nomatch hloop
        · rw [hv_loop] at hloop; dsimp only [Bind.bind, Except.bind] at hloop
          rw [pqi_mergeFieldsLoop_nil] at hloop
          injection hloop with hst; subst hst; exact ⟨rfl, rfl⟩
      · rw [pqi_mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
              V1State.mergeField V1State.encodeRaw
              (fun m v' => { m with inner := some (.v1 v') })
              ⟨vn1, ch1, some (.v1 v0)⟩ v0 v 3#32 [] d
              (by decide) (by decide) hv_len
              (by intro bs; simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge])] at hloop
        rcases hv_loop : Proto.mergeFieldsLoop V1State.mergeField
            (V1State.encodeRaw v).length v0 (V1State.encodeRaw v) d with e | v'
        · rw [hv_loop] at hloop; nomatch hloop
        · rw [hv_loop] at hloop; dsimp only [Bind.bind, Except.bind] at hloop
          rw [pqi_mergeFieldsLoop_nil] at hloop
          injection hloop with hst; subst hst; exact ⟨rfl, rfl⟩

private theorem pqi_decode_chainNone_params {m st : PqRatchetState}
    (hch_none : m.chain = none)
    (hlen : (PqRatchetState.encodeRaw m).length < 2 ^ 64)
    (hdec : PqRatchetState.decode (PqRatchetState.encodeRaw m) = .ok st) :
    st.chain = none ∧ st.versionNegotiation = m.versionNegotiation := by
  have henc : PqRatchetState.encodeRaw m =
      Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 m.versionNegotiation ++
        pqi_encodeOptInner m.inner := by
    unfold PqRatchetState.encodeRaw pqi_encodeOptInner
    rw [hch_none]
    cases m.inner <;> simp [Proto.encodeOptMessage]
  change Proto.mergeFieldsLoop PqRatchetState.mergeField
    (PqRatchetState.encodeRaw m).length default (PqRatchetState.encodeRaw m) (99 + 1) = .ok st at hdec
  rw [henc] at hlen hdec
  rw [pqi_pqRatchetState_step_tag1 default m.versionNegotiation _ 99 rfl hlen (by decide)] at hdec
  have hlen3 : (pqi_encodeOptInner m.inner).length < 2 ^ 64 := by
    simp only [List.length_append] at hlen; omega
  obtain ⟨hvn, hch⟩ := pqi_pqRatchetState_step_tag3
    { (default : PqRatchetState) with versionNegotiation := m.versionNegotiation }
    st m.inner 99 hlen3 hdec
  exact ⟨hch, hvn⟩

/-! ## `SpqrOooBounded` for initial SPQR states -/

theorem spqrOooBounded_is1StateRaw (F : ShaCompress) (d : Direction) (k : Bytes)
    (hk : k.length ≤ 2 ^ 32) :
    SpqrOooBounded (PqRatchetState.encodeRaw (is1StateRaw F d k)) := by
  intro st hdec
  have hlen : (PqRatchetState.encodeRaw (is1StateRaw F d k)).length < 2 ^ 64 := by
    have := is1StateRaw_encodeRaw_length_lt F d k hk
    omega
  obtain ⟨hch, hvn⟩ := pqi_decode_chainNone_params rfl hlen hdec
  refine ⟨fun c hc _ _ => ?_, fun v hv p hp => ?_⟩
  · rw [hch] at hc; cases hc
  · rw [hvn] at hv
    simp only [is1StateRaw, Option.mem_def, Option.some.injEq] at hv
    subst hv
    simp only [Option.mem_def, Option.some.injEq] at hp
    subst hp
    decide

end Symbolic.Swarm.CREF.Grow
