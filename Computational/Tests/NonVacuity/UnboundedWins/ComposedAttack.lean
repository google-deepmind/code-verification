/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.ReadableHeadline
public import Computational.Tests.NonVacuity.UnboundedWins.ProbHelpers
public import Computational.Tests.NonVacuity.UnboundedWins.SessionAttack
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto

/-!
# Unbounded-Adversary Non-Vacuity for Lemma 3 (`ComposedAdvantage`)

**Checked by Lean.** Strictly `0`-TCB (`Computational/Tests/NonVacuity/`).

Proves two complementary unbounded-adversary attacks against the live multi-session composed model
game `ComposedAdvantage (modelIface ...)` used by `ModelSecureStandardModelReadable` (Lemma 3a) and
`ModelSecureRandomOracleReadable` (Lemma 3b):

1. **Unlinked multi-session attack (`composed_unbounded_attack_unlinked`,
   `composed_unbounded_attack_unlinked_scenario`)**: holds for **every**
   `CompositionBaseScenario Pt S ℓ` (and `CompositionScenario Pt S ℓ`) with *zero* link between `P`
   and `(C, K, Dh)` and *zero* `δ_kem` hypothesis! Creates a self-session on principal `0`
   (`initPrin 0`, `genSPK 0 0`, `initiateNoOPK 0 0 bnd`, `startDR (.sendNoOPK 0 0)`), wraps
   Alice's epoch-1 ciphertext in its canonical tag-3 `PreKeySignalMessage` so Bob accepts (leaving
   `im.bobAccepted = true` and `im.ikACorrAtAccept = false`), and then runs the lifted 26-query tail
   of `SessionAttack.sessionUnboundedAdv` to win with advantage at least
   `1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)`.

2. **Linked epoch-1 attack at `P = modelPrims X W` (`bhE2EModelExp_epoch1_bias`,
   `composed_unbounded_attack_epoch1`)**: uses only 5 queries (`initPrin 0`, `genSPK 0 0`,
   `initiateNoOPK 0 0 bnd`, `startDR (.sendNoOPK 0 0)`, `chall 0 (.A, plain0 ℓ, plain1 ℓ, none)`)
   and requires only `1 ≤ qep`. Inverts `x25519Base` via `Classical.epsilon`, decapsulates the
   PQXDH KEM ciphertext via `ProbHelpers.bestKemSk`, recovers Alice's epoch-1 ratchet scalar via
   `SessionAttack.dhDlog`, and deterministically runs Bob's initial SPQR V1 receiver state to
   decrypt the epoch-1 challenge ciphertext with advantage at least `1 - 2 * δ_kem` (zero `δ_dh`
   and zero `δ_spqr` loss!). Also exported via `bhE2EModelExp_epoch1_bias` for `CliAttack`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.ComposedAttack

open CryptoGames CryptoGames.LibsignalSM Ratchet.LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM CKA
open CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Abstract
  CryptoVerification.E2E.Readable
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins spqrV1Init)
open CryptoGames.LibsignalSM.Proofs.Correctness (encT_injective KeyPair_generate_publicKey
  KeyPair_generate_privateKey dh_base_ne_zero rootCreateChain_encT)
open CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers
open CryptoVerification.Tests.NonVacuity.UnboundedWins.SessionAttack

/-! ## Wire-format, byte-conversion, and `WellFormedPrimitivesδ` helpers -/

private theorem bhReadProstVarint_varint_append (n : ℕ) :
    ∀ rest : List (BitVec 8),
      bhReadProstVarint (CryptoGames.LibsignalSessionApi.Prost.varint n ++ rest) =
        some (n, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rest
    rw [CryptoGames.LibsignalSessionApi.Prost.varint]
    split_ifs with hlt
    · simp [bhReadProstVarint, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256), hlt]
    · have hbnat : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hge : ¬ (n % 128 + 128 < 128) := by omega
      rw [List.cons_append, bhReadProstVarint]
      dsimp only
      simp only [hbnat, hge, ↓reduceIte,
        ih (n / 128) (Nat.div_lt_self (by omega) (by decide)) rest, Option.map_some,
        Option.some.injEq, Prod.mk.injEq]
      exact ⟨by rw [Nat.add_sub_cancel, Nat.mod_add_div], trivial⟩

private theorem prost_key_lt128 (t w : Nat) (h : 8 * t + w < 128) :
    CryptoGames.LibsignalSessionApi.Prost.key t w = [BitVec.ofNat 8 (8 * t + w)] := by
  unfold CryptoGames.LibsignalSessionApi.Prost.key
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  simp [h]

private theorem list_take_append_eq_len {α : Type} (a b : List α) (n : ℕ) (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h; exact List.take_left

private theorem list_drop_append_eq_len {α : Type} (a b : List α) (n : ℕ) (h : a.length = n) :
    (a ++ b).drop n = b := by
  subst h; exact List.drop_left

/-- Canonical tag-3 `PreKeySignalMessage` roundtrip: `bhDecodePreKeyMsgE` is a left inverse to
`wirePrekey :: ·.bytes`. -/
theorem bhDecodePreKeyMsgE_wirePrekey (m : PreKeyMessageFields) :
    bhDecodePreKeyMsgE (wirePrekey :: m.bytes) = some m := by
  have hraw : bhDecodePreKeyMsgERaw (wirePrekey :: m.bytes) = some m := by
    rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
    have hv33 : CryptoGames.LibsignalSessionApi.Prost.varint 33 = [0x21#8] := by
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]; simp
    have hv1569 : CryptoGames.LibsignalSessionApi.Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp only [show ¬ (1569 < 128) by omega, ↓reduceDIte]
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp [show 1569 / 128 < 128 by omega]
    have hkey := prost_key_lt128
    have hf2 : CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some (djbKey ⟨baseKeyL, hbk⟩)) =
        [0x12#8, 0x21#8, 0x05#8] ++ baseKeyL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hbk, show 32 + 1 = 33 from rfl,
        hkey 2 2 (by omega), hv33, List.cons_append, List.nil_append]
    have hf3 : CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some (djbKey ⟨idPubL, hid⟩)) =
        [0x1a#8, 0x21#8, 0x05#8] ++ idPubL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hid, show 32 + 1 = 33 from rfl,
        hkey 3 2 (by omega), hv33, List.cons_append, List.nil_append]
    have hf4 : CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some inner) =
        [0x22#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ inner := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [hkey 4 2 (by omega)]
    have hf5 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) =
        [0x28#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [hkey 5 0 (by omega)]
    have hf6 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) =
        [0x30#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [hkey 6 0 (by omega)]
    have hf7 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kpkId) =
        [0x38#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [hkey 7 0 (by omega)]
    have hf8 : CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some (kyberKey ⟨kyberCtL, hct⟩)) =
        [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kyberCtL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField kyberKey
      simp only [List.Vector.toList_mk, List.length_cons, hct, show 1568 + 1 = 1569 from rfl,
        hkey 8 2 (by omega), hv1569, List.cons_append, List.nil_append]
    let tail8 : List (BitVec 8) := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: kyberCtL
    let tail7 : List (BitVec 8) := 0x38#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat ++ tail8)
    let tail6 : List (BitVec 8) := 0x30#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat ++ tail7)
    let tail5 : List (BitVec 8) := 0x28#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat ++ tail6)
    let tail4 : List (BitVec 8) :=
      0x22#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ (inner ++ tail5))
    let tail3 : List (BitVec 8) := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
    let tail2 : List (BitVec 8) := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
    have hbytes :
        (PreKeyMessageFields.mk regId opkId spkId kpkId
          ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL, hid⟩ inner).bytes =
        versionByte currentVersion ::
          (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) := by
      unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
      rw [hf2, hf3, hf4, hf5, hf6, hf7, hf8]
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8, List.append_assoc]
    have hopk_parse : bhParseOptPreKeyId
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) =
        some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
      cases opkId with
      | none =>
        simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field, tail2, bhParseOptPreKeyId]
      | some v =>
        have hf1 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 (some v) =
            0x08#8 :: CryptoGames.LibsignalSessionApi.Prost.varint v.toNat := by
          unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
          rw [hkey 1 0 (by omega)]; rfl
        rw [hf1, List.cons_append]
        simp [bhParseOptPreKeyId, bhReadProstVarint_varint_append]
    rw [hbytes]
    unfold bhDecodePreKeyMsgERaw
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hopk_parse, Option.bind]
    have ht1 : (baseKeyL ++ tail3).take 32 = baseKeyL := list_take_append_eq_len _ _ 32 hbk
    have hd1 : (baseKeyL ++ tail3).drop 32 = tail3 := list_drop_append_eq_len _ _ 32 hbk
    have ht2 : (idPubL ++ tail4).take 32 = idPubL := list_take_append_eq_len _ _ 32 hid
    have hd2 : (idPubL ++ tail4).drop 32 = tail4 := list_drop_append_eq_len _ _ 32 hid
    have ht3 : (inner ++ tail5).take inner.length = inner := List.take_left
    have hd3 : (inner ++ tail5).drop inner.length = tail5 := List.drop_left
    have ht4 : kyberCtL.take 1568 = kyberCtL := by simp [hct]
    cases opkId <;>
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8,
        bhParseDjbKeyField, bhParseInnerMsgFieldWithRest,
        bhReadProstVarint_varint_append, bhParseUint32Field,
        bhParseKyberCtField, Option.bind, ht1, hd1, ht2, hd2, ht3, hd3, ht4, hbk, hid, hct]
  unfold bhDecodePreKeyMsgE
  rw [hraw]
  simp

private theorem versionByte_ne_wirePrekey (v : BitVec 8) : versionByte v ≠ wirePrekey := by
  revert v; decide

private theorem bhDecodePreKeyMsgE_of_head_ne {c : Bytes} (h : c.head? ≠ some wirePrekey) :
    bhDecodePreKeyMsgE c = none := by
  unfold bhDecodePreKeyMsgE
  cases c with
  | nil => rfl
  | cons t rest =>
    cases rest with
    | nil => rfl
    | cons v proto =>
      have hne : t ≠ wirePrekey := fun ht => h (by simp [ht])
      unfold bhDecodePreKeyMsgERaw
      simp [hne]

/-- Any ciphertext emitted by `Params.send` is either empty or starts with
`versionByte v ≠ wirePrekey`, so `bhDecodePreKeyMsgE` always returns `none` on it. -/
theorem bhDecodePreKeyMsgE_params_send_none {PQ PQC : Type} [Inhabited PQ]
    (P : Params PQ PQC) (g : GhostState PQ) (m : List (BitVec 8)) (r : PQC) :
    bhDecodePreKeyMsgE (P.send g m r).2 = none := by
  unfold Params.send SessionState.messageEncrypt
  cases h1 : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with
  | mk r1 taken =>
    cases r1 with
    | error _ => rfl
    | ok otr =>
      dsimp only
      cases h2 : Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m
          (g.session.encryptAddresses (P.sendAddrs g.party)) r) otr with
      | mk r2 otr' =>
        cases r2 with
        | error _ => rfl
        | ok msg =>
          dsimp only
          have hhead : msg.serialized.head? ≠ some wirePrekey := by
            have mexec_bind : ∀ {S α β : Type} (m1 : Mut S α) (f : α → Mut S β) (s : S),
                Mut.exec (m1 >>= f) s =
                  match Mut.exec m1 s with
                  | (.ok a, s') => Mut.exec (f a) s'
                  | (.error e, s') => (.error e, s') := fun m1 f s => by
              unfold Mut.exec
              rw [show ExceptT.run (m1 >>= f) = ExceptT.run m1 >>= ExceptT.bindCont f from rfl,
                StateT.run_bind]
              cases StateT.run (ExceptT.run m1) s with | mk r s' => cases r <;> rfl
            unfold OutgoingTripleRatchet.encrypt at h2
            rw [mexec_bind] at h2
            have hg : Mut.exec (get : Mut (OutgoingTripleRatchet PQ) _) otr = (.ok otr, otr) := rfl
            rw [hg] at h2; dsimp only at h2
            by_cases hp : P.spqr.sendPanics otr.pqrState r = true
            · simp only [hp, ↓reduceIte] at h2
              rw [mexec_bind] at h2
              have hth : Mut.exec (throw SignalProtocolError.panic : Mut (OutgoingTripleRatchet PQ) Unit) otr =
                  (.error .panic, otr) := rfl
              rw [hth] at h2; cases h2
            · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h2
              cases hsp : P.spqr.send otr.pqrState r with
              | none => simp only [hsp] at h2; cases h2
              | some t =>
                rcases t with ⟨newPqrState, pqrKey, pqrMsg⟩
                simp only [hsp] at h2
                rw [mexec_bind] at h2
                cases hnk : otr.senderChainKey.nextChainKey P.C.F with
                | error e =>
                  rw [hnk] at h2
                  have hl : Mut.exec (liftE (.error e) : Mut (OutgoingTripleRatchet PQ) ChainKey) otr =
                      (.error e, otr) := rfl
                  rw [hl] at h2; cases h2
                | ok next =>
                  rw [hnk] at h2
                  have hl : Mut.exec (liftE (.ok next) : Mut (OutgoingTripleRatchet PQ) ChainKey) otr =
                      (.ok next, otr) := rfl
                  rw [hl] at h2; dsimp only at h2
                  rw [mexec_bind] at h2
                  have hset : Mut.exec (set { otr with senderChainKey := next, pqrState := newPqrState } :
                      Mut (OutgoingTripleRatchet PQ) Unit) otr =
                      (.ok (), { otr with senderChainKey := next, pqrState := newPqrState }) := rfl
                  rw [hset] at h2; dsimp only at h2
                  cases h2
                  simp [SignalMessage.new, serializeContent, versionByte_ne_wirePrekey]
          exact bhDecodePreKeyMsgE_of_head_ne hhead

private theorem extractLsb'_bytesToKey32 :
    ∀ (bs : List (BitVec 8)) (j : ℕ) (hj : j < bs.length), bs.length ≤ 32 →
      (HKDF.bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j]'hj := by
  intro bs
  induction bs with
  | nil => intro j hj; simp at hj
  | cons b rest ih =>
    intro j hj hlen
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [HKDF.bytesToKey32, List.foldr_cons, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
        show i < 256 by omega]
      rfl
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      have hlen' : rest.length ≤ 32 := by simp at hlen; omega
      have hsub : (HKDF.bytesToKey32 (b :: rest)).extractLsb' (8 * (j + 1)) 8 =
          (HKDF.bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h1 : 8 * (j + 1) + i < 256 := by omega
        have h2 : ¬ (8 * (j + 1) + i < 8) := by omega
        have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          BitVec.getLsbD_of_ge b (i := 8 * (j + 1) + i) (by omega)
        simp only [HKDF.bytesToKey32, List.foldr_cons, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
          BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
          h1, h2, decide_false, Bool.not_false, h3, hb, Bool.or_false]
      rw [hsub]
      exact ih j hj' hlen'

private theorem ofU8_toU8_eq (l : List (BitVec 8)) : ofU8 (toU8 l) = l := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    unfold ofU8 toU8 at ih ⊢
    simp only [List.map_cons, ih]

/-- For any 32-byte `spkSk`, `KeyPair.generate W.C (bhBytesWord spkSk)` has public key
`⟨u8Vec 32 ((modelPrims X W).x25519Base spkSk)⟩`. -/
theorem keyPair_generate_bhBytesWord_pub (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (spkSk : SignalPqxdh.Bytes) (hlen : spkSk.length = 32) :
    (KeyPair.generate W.C (bhBytesWord spkSk)).publicKey =
      ⟨u8Vec 32 ((modelPrims X W).x25519Base spkSk)⟩ := by
  have hof : (ofU8 spkSk).length = 32 := by simp [ofU8, hlen]
  have hu8 : (u8Vec 32 spkSk).toList = ofU8 spkSk := by
    simp [u8Vec, fitVec, hof]
  have hkeyVec : Ratchet.keyToBytesVec32 (bhBytesWord spkSk) = u8Vec 32 spkSk := by
    apply List.Vector.eq
    rw [hu8]
    change HMAC.keyToBytes32 (HKDF.bytesToKey32 (ofU8 spkSk)) = ofU8 spkSk
    refine List.ext_getElem (by simp [HMAC.keyToBytes32, hof]) fun j _ h2 => ?_
    simp only [HMAC.keyToBytes32, List.getElem_ofFn]
    exact extractLsb'_bytesToKey32 (ofU8 spkSk) j h2 (by omega)
  have hvec : u8Vec 32 (vecU8 (W.C.pubKey (Ratchet.clampScalar (u8Vec 32 spkSk)))) =
      W.C.pubKey (Ratchet.clampScalar (u8Vec 32 spkSk)) := by
    apply List.Vector.eq
    set v := W.C.pubKey (Ratchet.clampScalar (u8Vec 32 spkSk))
    have hof2 : ofU8 (vecU8 v) = v.toList := ofU8_toU8_eq _
    simp [u8Vec, fitVec, hof2]
  change (KeyPair.generate W.C (bhBytesWord spkSk)).publicKey =
    ⟨u8Vec 32 (vecU8 (W.C.pubKey (Ratchet.clampScalar (u8Vec 32 spkSk))))⟩
  rw [hvec]
  unfold KeyPair.generate
  dsimp only
  rw [hkeyVec]

/-- Well-formedness implies `hkdfDerive96` always produces three 32-byte keys. -/
theorem hkdfDerive96_lengths_of_wf (P : SignalPqxdh.Primitives)
    (hWF : SignalPqxdh.WellFormedPrimitivesδ P) (secrets : SignalPqxdh.Bytes) :
    (P.hkdfDerive96 secrets).rootKey.length = 32 ∧
    (P.hkdfDerive96 secrets).chainKey.length = 32 ∧
    (P.hkdfDerive96 secrets).pqrKey.length = 32 := by
  rw [hWF.hkdfDerive96_eq_ref]
  simp [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref, SignalPqxdh.hmacSha256Ref,
    SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

/-! ## Flattening `composedExp (modelIface ...)` to `bhE2EDrvImplWith` -/

/-- Model-state E2E experiment running directly over `bhE2EDrvImplWith` (definitionally identical to
`cliE2EExpWithKi true`). -/
@[expose] def bhE2EModelExp {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', σ) ← (simulateQ (bhE2EDrvImplWith P ki C K qep decT encT) B).run
    { b := b, st := SignalPqxdh.KeyIndState.empty S true }
  if !allTestedSessionsFresh P σ.st then $ᵗ Bool
  else return (b' == b || bhE2EDrvWon σ b)

private theorem simulateQ_direct_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp

private theorem run_monadLift_stateT {S α : Type} (m : ProbComp α) (s : S) :
    (monadLift m : StateT S ProbComp α).run s = m >>= fun a => pure (a, s) := rfl

private theorem mem_support_run_monadLift_stateT {S α : Type} (m : ProbComp α) (s : S)
    (p : α × S) (hp : p ∈ support ((monadLift m : StateT S ProbComp α).run s)) :
    p.1 ∈ support m ∧ p.2 = s := by
  rw [run_monadLift_stateT, MonadAttach.mem_support_bind] at hp
  obtain ⟨a, ha, heq⟩ := hp
  simp only [support_pure, Set.mem_singleton_iff] at heq
  cases heq
  exact ⟨ha, rfl⟩

private theorem transmitR_none_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (m : Msg) (s₁ : GameState St Msg C)
    (hSendOK : cfg.sendOK gs P = true) (hWin : gs.win = false)
    (hEp : gs.epMgmt Δ qep P false = some s₁) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inl (.inl (.inl (P, m, none)))))).run gs =
    ($ᵗ Coins : ProbComp Coins) >>= fun coins =>
      let out := sm.send (s₁.st P) m coins
      let gs₁ := s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false
      pure (some out.2, gs₁) := by
  have hSam : samIfNec (Coins := Coins) none =
      (($ᵗ Coins : ProbComp Coins) >>= fun c => pure (c, false)) := rfl
  change (transmitR sm Δ qep cfg (P, m, none)).run gs = _
  unfold transmitR transmitImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendOK, hWin,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_monadLift_stateT, hSam,
    bind_assoc, hEp, StateT.run_set, StateT.run_pure]
  rfl

private theorem challR_none_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (m0 m1 : Msg) (s₁ : GameState St Msg C)
    (hSendOK : cfg.sendOK gs P = true) (hWin : gs.win = false)
    (hEp : gs.epMgmt Δ qep P false = some s₁)
    (hSafe : s₁.safeCh Δ P = true) (hAllow : cfg.base.challAllowedIn (s₁.epoch P) = true) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inl (.inl (.inr (P, m0, m1, none)))))).run gs =
    ($ᵗ Coins : ProbComp Coins) >>= fun coins =>
      let msg := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m1 else m0)
      let out := sm.send (s₁.st P) msg coins
      let gs₁ := s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true
      pure (some out.2, gs₁) := by
  have hSam : samIfNec (Coins := Coins) none =
      (($ᵗ Coins : ProbComp Coins) >>= fun c => pure (c, false)) := rfl
  change (challR sm Δ qep cfg (P, m0, m1, none)).run gs = _
  unfold challR SM.challImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendOK, hWin,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_monadLift_stateT, hSam,
    bind_assoc, hEp, hSafe, hAllow, Bool.or_self, StateT.run_set, StateT.run_pure]
  rfl

private theorem mem_support_transmitR_none {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (m : Msg)
    (p : Option C × GameState St Msg C)
    (hp : p ∈ support ((SM.oracleImplR sm Δ qep cfg (.inl (.inl (.inl (.inl (P, m, none)))))).run gs)) :
    p.1 = none ∨ ∃ (s₁ : GameState St Msg C) (coins : Coins),
      p.1 = some (sm.send (s₁.st P) m coins).2 := by
  change p ∈ support ((transmitR sm Δ qep cfg (P, m, none)).run gs) at hp
  unfold transmitR transmitImpl at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  split_ifs at hp
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Or.inl rfl
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Or.inl rfl
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hp
      obtain ⟨⟨⟨coins, bad⟩, s'⟩, hsam, hp⟩ := hp
      obtain ⟨_, hs'⟩ := mem_support_run_monadLift_stateT (samIfNec (Coins := Coins) none) gs _ hsam
      rw [hs'] at hp
      cases hEp : gs.epMgmt Δ qep P bad with
      | none =>
        rw [hEp] at hp
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Or.inl rfl
      | some s₁ =>
        rw [hEp] at hp
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hp
        subst hp
        exact Or.inr ⟨s₁, coins, rfl⟩

private theorem simulateQ_flattenImpl_modelReassoc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {α : Type} (oa : OracleComp (composedSpec S ℓ (GhostState Bytes)) α)
    (σ : BHE2EDrvState S ℓ) :
    ((simulateQ
        (flattenImpl (fun d : BHE2EDrvState S ℓ => d.st) (fun d st => { d with st := st })
          (bhE2EDrvImplWith P ki C K qep decT encT) ∘ₛ modelReassoc)
        oa).run σ).run σ.st =
    (fun p => (p, p.2.st)) <$>
      (simulateQ (bhE2EDrvImplWith P ki C K qep decT encT) (simulateQ modelReassoc oa)).run σ := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure a =>
    simp [simulateQ_pure]
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hq :
        (((flattenImpl (fun d : BHE2EDrvState S ℓ => d.st) (fun d st => { d with st := st })
            (bhE2EDrvImplWith P ki C K qep decT encT) ∘ₛ modelReassoc) q).run σ).run σ.st =
        (fun p => (p, p.2.st)) <$>
          ((simulateQ (bhE2EDrvImplWith P ki C K qep decT encT) (modelReassoc q)).run σ) := by
      rcases q with (((n | kq) | cq) | dq) <;>
        simp [QueryImpl.compose, modelReassoc, flattenImpl, StateT.run_mk]
    rw [hq]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun p => ?_
    simpa [map_eq_bind_pure_comp] using ih p.1 p.2

/-- `composedExp (modelIface ...)` equals `bhE2EModelExp` applied to `modelAdvRun A`. -/
theorem composedExp_modelIface_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) :
    composedExp (modelIface (ℓ := ℓ) P ki C K qep decT encT) A =
      bhE2EModelExp P ki C K qep decT encT (modelAdvRun A) := by
  unfold composedExp modelIface bhE2EModelExp modelAdvRun
  dsimp only
  refine bind_congr fun b => ?_
  rw [simulateQ_flattenImpl_modelReassoc P ki C K qep decT encT A
    { b := b, st := SignalPqxdh.KeyIndState.empty S true }]
  simp [bind_map_left]

/-! ## Self-session 4-query handshake prefix (`initPrin`, `genSPK`, `initiateNoOPK`, `startDR`) -/

/-- Exact 4-query self-session prefix on `unifSpec + bhTargetGameSpec`: initializes principal `0`,
generates SPK bundle `(0, 0)`, initiates a no-OPK handshake from `0` to `0`, and promotes it via
`startDR (.sendNoOPK 0 0)`. -/
@[expose] def selfSessionPrefixTarget (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (Option (SignalPqxdh.Bytes × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr)) := do
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  let r1 ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
    (.inr (.inl (.inl (.initPrin u0))))
  match r1 with
  | .initPrinResp ik0 _ =>
    let r2 ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (.inr (.inl (.inl (.genSPK u0 j0))))
    match r2 with
    | .bundleResp bnd =>
      let r3 ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        (.inr (.inl (.inl (.initiateNoOPK u0 i0 bnd))))
      match r3 with
      | .hdrResp hdr =>
        let r4 ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inl (.inr (.startDR (.sendNoOPK u0 i0)))))
        match r4 with
        | some 0 => return some (ik0, bnd, hdr)
        | _ => return none
      | _ => return none
    | _ => return none
  | _ => return none

/-- Exact `BHE2EDrvState` produced after `selfSessionPrefixTarget` on sampled handshake coins. -/
def selfSessionDrvState (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (secIKA0 spkSk rSpk pqspkPk pqspkSk rPq ekASk ss kemCt : SignalPqxdh.Bytes)
    (drKeyRand : SignalPqxdh.DRKey) (aliceCoins : BitVec 256) (b : Bool) :
    BHE2EDrvState S ℓ :=
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  let ik0 := P.x25519Base secIKA0
  let spkPk := P.x25519Base spkSk
  let spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk
  let pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq
  let bnd : SignalPqxdh.PreKeyBundleInput :=
    { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk, spkSig := spkSig,
      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk, pqspkSig := pqspkSig }
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 secIKA0 spkPk
  let dh2 := P.x25519 ekASk ik0
  let dh3 := P.x25519 ekASk spkPk
  let dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
  let hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := ik0, ekAPk := ekAPk, spkId := UInt32.ofNat 0, opkId? := none,
      pqspkId := UInt32.ofNat 0, kemCt := kemCt }
  let uEntry : SignalPqxdh.PrincipalEntry :=
    { secIKA0 := secIKA0, ikAPk := ik0, secIKAsign := secIKA0, ikSignPk := ik0, corrupted := false }
  let bEntry : SignalPqxdh.SpkBundleEntry :=
    { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk, pqspkPk := pqspkPk,
      pqspkSig := pqspkSig, revealed := true }
  let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
    { sid := .sendNoOPK u0 i0, honestPeer := some 0, peerIkPk := ik0, peerSpkPk := spkPk,
      peerOpkPk? := none, peerPqspkPk := pqspkPk, spkHonest := true, opkHonest := false,
      pqspkHonest := true, ekASk := ekASk, fresh := true, drKeyReal := dk,
      drKeyRand := drKeyRand, hdr := hdr, tested := true }
  let id0 := bhIdKeyOf ik0
  let spkCoins := bhBytesWord spkSk
  let kS := bhKeySOf dk aliceCoins
  let spqr := spqrV1SessionUniformCoins C.F K
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr id0 id0) ℓ spkCoins
  let inst : BHModelInst S ℓ :=
    { sid := .sendNoOPK u0 i0, hdr := hdr, idA := id0, idB := id0, spkCoins := spkCoins,
      gs := some (SM.initState sch.sendPart kS b) }
  let im : ModelDriverInstanceMeta S :=
    { respPrin := some u0, respSpkIdx := some j0, instOpkId? := none }
  let stFinal : SignalPqxdh.KeyIndState S :=
    { (SignalPqxdh.KeyIndState.empty S true) with
      principals := [(0, uEntry)]
      spkBundles := [((0, 0), bEntry)]
      sessions := [sessEntry] }
  { prins := [(u0, ik0)]
    bundles := [((u0, j0), (spkPk, pqspkPk))]
    sends := [(.sendNoOPK u0 i0, bnd, hdr)]
    insts := [inst]
    instMeta := [im]
    st := stFinal
    b := b }

private theorem selfSessionDrvState_fresh (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (secIKA0 spkSk rSpk pqspkPk pqspkSk rPq ekASk ss kemCt : SignalPqxdh.Bytes)
    (drKeyRand : SignalPqxdh.DRKey) (aliceCoins : BitVec 256) (b : Bool) :
    allTestedSessionsFresh P
      (selfSessionDrvState S ℓ P C K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk pqspkSk rPq
        ekASk ss kemCt drKeyRand aliceCoins b).st = true := by
  simp [allTestedSessionsFresh, selfSessionDrvState, SignalPqxdh.KeyIndState.empty,
    SignalPqxdh.isKeyIndInitStillFresh, SignalPqxdh.keyIndInitCorruptionClause,
    SignalPqxdh.isHonestUncorruptedPeer, SignalPqxdh.findHonestPrincipal]

private theorem selfSessionPrefix_evalDist {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (hWF : SignalPqxdh.WellFormedPrimitivesδ P)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (b : Bool)
    (cont : Option (SignalPqxdh.Bytes × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr) →
      BHE2EDrvState S ℓ → ProbComp Bool) :
    𝒟[(simulateQ (bhE2EDrvImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT)
        (selfSessionPrefixTarget S ℓ hNid hNrecv hNsend)).run
        { b := b, st := SignalPqxdh.KeyIndState.empty S true } >>= fun p => cont p.1 p.2] =
    𝒟[do
      let secIKA0 ← SignalPqxdh.sampleScalar32
      let spkSk ← SignalPqxdh.sampleScalar32
      let rSpk ← SignalPqxdh.sampleRandom64
      let kemSeed ← SignalPqxdh.sampleRandom64
      let rPq ← SignalPqxdh.sampleRandom64
      let ekASk ← SignalPqxdh.sampleScalar32
      let kemCoins ← SignalPqxdh.sampleCoins32
      let drKeyRand ← SignalPqxdh.sampleDRKey96
      let aliceCoins ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let pqspkPk := (P.kemKeyGen kemSeed).1
      let pqspkSk := (P.kemKeyGen kemSeed).2
      let ik0 := P.x25519Base secIKA0
      let spkPk := P.x25519Base spkSk
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
          spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
          opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
          pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
      let (ss, kemCt) := (P.kemEncaps pqspkPk kemCoins).getD ([], [])
      let hdr : SignalPqxdh.HandshakeHdr :=
        { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
          pqspkId := UInt32.ofNat 0, kemCt := kemCt }
      cont (some (ik0, bnd, hdr))
        (selfSessionDrvState S ℓ P C K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk pqspkSk rPq
          ekASk ss kemCt drKeyRand aliceCoins b)] := by
  let impl := bhE2EDrvImplWith (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  unfold selfSessionPrefixTarget
  simp only [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, bind_assoc]
  -- Step 1: `initPrin u0`
  have h1 :
      (impl (.inr (.inl (.inl (.initPrin u0))))).run
        { b := b, st := SignalPqxdh.KeyIndState.empty S true } =
      SignalPqxdh.sampleScalar32 >>= fun secIKA0 =>
        let ik0 := P.x25519Base secIKA0
        let uEntry : SignalPqxdh.PrincipalEntry :=
          { secIKA0 := secIKA0, ikAPk := ik0, secIKAsign := secIKA0, ikSignPk := ik0,
            corrupted := false }
        pure (SignalPqxdh.KeyIndResponse.initPrinResp ik0 ik0,
          { prins := [(u0, ik0)],
            st := { (SignalPqxdh.KeyIndState.empty S true) with principals := [(0, uEntry)] },
            b := b }) := by
    simp [impl, bhE2EDrvImplWith, bhDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
      bhBaseMirror, SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.KeyIndState.empty, u0,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift,
      monadLift_self, pure_bind]
  rw [h1, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secIKA0 _ => ?_
  set ik0 := P.x25519Base secIKA0
  set uEntry : SignalPqxdh.PrincipalEntry :=
    { secIKA0 := secIKA0, ikAPk := ik0, secIKAsign := secIKA0, ikSignPk := ik0, corrupted := false }
  set σ1 : BHE2EDrvState S ℓ :=
    { prins := [(u0, ik0)],
      st := { (SignalPqxdh.KeyIndState.empty S true) with principals := [(0, uEntry)] },
      b := b }
  simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, StateT.run_bind, bind_assoc]
  -- Step 2: `genSPK u0 j0`
  have h2 :
      (impl (.inr (.inl (.inl (.genSPK u0 j0))))).run σ1 =
      SignalPqxdh.sampleScalar32 >>= fun spkSk =>
      SignalPqxdh.sampleRandom64 >>= fun rSpk =>
      SignalPqxdh.sampleRandom64 >>= fun kemSeed =>
      SignalPqxdh.sampleRandom64 >>= fun rPq =>
        let pqPair := P.kemKeyGen kemSeed
        let spkPk := P.x25519Base spkSk
        let spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk
        let pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqPair.1) rPq
        let bEntry : SignalPqxdh.SpkBundleEntry :=
          { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqPair.2,
            pqspkPk := pqPair.1, pqspkSig := pqspkSig }
        let bnd : SignalPqxdh.PreKeyBundleInput :=
          { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk, spkSig := spkSig,
            opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqPair.1, pqspkSig := pqspkSig }
        pure (SignalPqxdh.KeyIndResponse.bundleResp bnd,
          { σ1 with
            bundles := [((u0, j0), (spkPk, pqPair.1))],
            st := { σ1.st with spkBundles := [((0, 0), bEntry)] } }) := by
    simp [impl, bhE2EDrvImplWith, bhDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
      bhBaseMirror, SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.pqxdhKeyIndImpl,
      SignalPqxdh.sampleKemKeyGen, SignalPqxdh.KeyIndState.empty, σ1, uEntry, u0, j0,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift,
      monadLift_self, pure_bind]
  rw [h2, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun spkSk hSpkSup => ?_
  have hSpkLen : spkSk.length = 32 := mem_support_sampleScalar32_length hSpkSup
  rw [bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rSpk _ => ?_
  rw [bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun kemSeed _ => ?_
  rw [bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rPq _ => ?_
  set pqspkPk := (P.kemKeyGen kemSeed).1
  set pqspkSk := (P.kemKeyGen kemSeed).2
  have hPqPkLen : pqspkPk.length = 1568 := (hWF.kemKeyGen_valid kemSeed).1
  set spkPk := P.x25519Base spkSk
  set spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk
  set pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq
  set bEntry : SignalPqxdh.SpkBundleEntry :=
    { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk,
      pqspkPk := pqspkPk, pqspkSig := pqspkSig }
  set bnd : SignalPqxdh.PreKeyBundleInput :=
    { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk, spkSig := spkSig,
      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk, pqspkSig := pqspkSig }
  set σ2 : BHE2EDrvState S ℓ :=
    { σ1 with
      bundles := [((u0, j0), (spkPk, pqspkPk))],
      st := { σ1.st with spkBundles := [((0, 0), bEntry)] } }
  simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, StateT.run_bind, bind_assoc]
  -- Step 3: `initiateNoOPK u0 i0 bnd`
  have hSigSpk : P.sigVerify ik0 (SignalPqxdh.encodeEC spkPk) spkSig = true := by
    have hpk : ik0 = P.sigPkGen secIKA0 := by rw [hWF.sigPkGen_eq_x25519Base]
    rw [hpk]; exact hWF.sig_corr secIKA0 _ rSpk
  have hSigPq : P.sigVerify ik0 (SignalPqxdh.encodeKEM pqspkPk) pqspkSig = true := by
    have hpk : ik0 = P.sigPkGen secIKA0 := by rw [hWF.sigPkGen_eq_x25519Base]
    rw [hpk]; exact hWF.sig_corr secIKA0 _ rPq
  have h3 :
      (impl (.inr (.inl (.inl (.initiateNoOPK u0 i0 bnd))))).run σ2 =
      SignalPqxdh.sampleScalar32 >>= fun ekASk =>
      SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
        match P.kemEncaps pqspkPk kemCoins with
        | none => pure (SignalPqxdh.KeyIndResponse.noneResp, σ2)
        | some (ss, kemCt) =>
          SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
            let ekAPk := P.x25519Base ekASk
            let dh1 := P.x25519 secIKA0 spkPk
            let dh2 := P.x25519 ekASk ik0
            let dh3 := P.x25519 ekASk spkPk
            let dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
            let hdr : SignalPqxdh.HandshakeHdr :=
              { ikAPk := ik0, ekAPk := ekAPk, spkId := UInt32.ofNat 0, opkId? := none,
                pqspkId := UInt32.ofNat 0, kemCt := kemCt }
            let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
              { sid := .sendNoOPK u0 i0, honestPeer := some 0, peerIkPk := ik0, peerSpkPk := spkPk,
                peerOpkPk? := none, peerPqspkPk := pqspkPk, spkHonest := true, opkHonest := false,
                pqspkHonest := true, ekASk := ekASk, fresh := true, drKeyReal := dk,
                drKeyRand := drKeyRand, hdr := hdr, tested := false }
            pure (SignalPqxdh.KeyIndResponse.hdrResp hdr,
              { σ2 with
                sends := [(.sendNoOPK u0 i0, bnd, hdr)],
                st := { σ2.st with sessions := [sessEntry] } }) := by
    have hkosk : SignalPqxdh.koskBundleOk P σ2.st.principals σ2.st.spkBundles
        σ2.st.opkEntries σ2.st.advKeys bnd = true := by
      simp [SignalPqxdh.koskBundleOk, SignalPqxdh.isGameIdKey, SignalPqxdh.isGameSpk,
        SignalPqxdh.findHonestPrincipal, σ2, σ1, uEntry, bEntry, bnd]
    have hres : SignalPqxdh.resolveSigPk P σ2.st.principals bnd.ikB = ik0 := by
      simp [SignalPqxdh.resolveSigPk, SignalPqxdh.findHonestPrincipal, σ2, σ1, uEntry, bnd]
    have hKiOk : bhDrvKiQueryOk P σ2.toModelDriverBase (.initiateNoOPK u0 i0 bnd) = true := by
      simp [bhDrvKiQueryOk, bhDrvInitiateIkOk, σ2, σ1, bnd]
    have hRef : bhKiRefusedByInstMeta σ2.instMeta (.initiateNoOPK u0 i0 bnd) = false := rfl
    have hRunKi :
        (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.initiateNoOPK u0 i0 bnd)).run σ2.st =
        SignalPqxdh.sampleScalar32 >>= fun ekASk =>
        SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
          match P.kemEncaps pqspkPk kemCoins with
          | none => pure (SignalPqxdh.KeyIndResponse.noneResp, σ2.st)
          | some (ss, kemCt) =>
            SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
              let ekAPk := P.x25519Base ekASk
              let dh1 := P.x25519 secIKA0 spkPk
              let dh2 := P.x25519 ekASk ik0
              let dh3 := P.x25519 ekASk spkPk
              let dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
              let hdr : SignalPqxdh.HandshakeHdr :=
                { ikAPk := ik0, ekAPk := ekAPk, spkId := UInt32.ofNat 0, opkId? := none,
                  pqspkId := UInt32.ofNat 0, kemCt := kemCt }
              let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
                { sid := .sendNoOPK u0 i0, honestPeer := some 0, peerIkPk := ik0, peerSpkPk := spkPk,
                  peerOpkPk? := none, peerPqspkPk := pqspkPk, spkHonest := true, opkHonest := false,
                  pqspkHonest := true, ekASk := ekASk, fresh := true, drKeyReal := dk,
                  drKeyRand := drKeyRand, hdr := hdr, tested := false }
              pure (SignalPqxdh.KeyIndResponse.hdrResp hdr,
                { σ2.st with sessions := [sessEntry] }) := by
      have hFindP : σ2.st.principals.find? (fun (idx, _) => idx == u0.val) = some (0, uEntry) := by
        simp [σ2, σ1, u0]
      unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal SignalPqxdh.pqxdhKeyIndImpl
        SignalPqxdh.runKeyIndInitiate
      simp only [StateT.run_bind, StateT.run_get, pure_bind,
        show bnd.opkB? = none from rfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        show σ2.st.sessions = [] from rfl, List.any_nil, hFindP, hkosk, Bool.not_true,
        run_monadLift_stateT, bind_assoc, hres]
      refine bind_congr fun ekASk => ?_
      refine bind_congr fun kemCoins => ?_
      cases henc : P.kemEncaps pqspkPk kemCoins with
      | none =>
        simp [bnd, StateT.run_pure]
      | some p =>
        rcases p with ⟨ss, kemCt⟩
        simp [SignalPqxdh.evalHkdfOrRo, SignalPqxdh.isHonestUncorruptedPeer,
          SignalPqxdh.findHonestPrincipal, SignalPqxdh.checkBundleProvenance,
          SignalPqxdh.keyIndPartnerRandKey?, StateT.run_bind,
          StateT.run_set, σ2, σ1, uEntry, bEntry, bnd, u0, i0,
          SignalPqxdh.KeyIndState.empty, hSigSpk, hSigPq, pure_bind]
    unfold impl bhE2EDrvImplWith
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, run_monadLift_stateT,
      pure_bind, hKiOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hRunKi, bind_assoc]
    refine bind_congr fun ekASk => ?_
    refine bind_congr fun kemCoins => ?_
    cases P.kemEncaps pqspkPk kemCoins with
    | none => simp [bhE2EMirror, bhBaseMirror]
    | some p =>
      rcases p with ⟨ss, kemCt⟩
      simp [bhE2EMirror, bhBaseMirror, σ2, σ1]
  rw [h3, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ekASk _ => ?_
  rw [bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun kemCoins hKemSup => ?_
  have hKemLen : kemCoins.length = 32 := mem_support_sampleCoins32_length hKemSup
  have hEncSome := hWF.kemEncaps_isSome pqspkPk kemCoins hPqPkLen hKemLen
  rcases Option.isSome_iff_exists.mp hEncSome with ⟨⟨ss, kemCt⟩, hEncEq⟩
  simp only [hEncEq, Option.getD_some, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun drKeyRand _ => ?_
  simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, StateT.run_bind, bind_assoc]
  -- Step 4: `startDR (.sendNoOPK u0 i0)`
  set ekAPk := P.x25519Base ekASk
  set dh1 := P.x25519 secIKA0 spkPk
  set dh2 := P.x25519 ekASk ik0
  set dh3 := P.x25519 ekASk spkPk
  set dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
  set hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := ik0, ekAPk := ekAPk, spkId := UInt32.ofNat 0, opkId? := none,
      pqspkId := UInt32.ofNat 0, kemCt := kemCt }
  set sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
    { sid := .sendNoOPK u0 i0, honestPeer := some 0, peerIkPk := ik0, peerSpkPk := spkPk,
      peerOpkPk? := none, peerPqspkPk := pqspkPk, spkHonest := true, opkHonest := false,
      pqspkHonest := true, ekASk := ekASk, fresh := true, drKeyReal := dk,
      drKeyRand := drKeyRand, hdr := hdr, tested := false }
  set σ3 : BHE2EDrvState S ℓ :=
    { σ2 with
      sends := [(.sendNoOPK u0 i0, bnd, hdr)],
      st := { σ2.st with sessions := [sessEntry] } }
  have ⟨hrk, hck, hpqr⟩ : dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 :=
    hkdfDerive96_lengths_of_wf P hWF (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
  have h4 :
      (impl (.inr (.inl (.inr (.startDR (.sendNoOPK u0 i0)))))).run σ3 =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun aliceCoins =>
        pure (some 0,
          selfSessionDrvState S ℓ P C K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk pqspkSk rPq
            ekASk ss kemCt drKeyRand aliceCoins b) := by
    have hGuard : bhE2EGuard σ3 (.sendNoOPK u0 i0) = some (hdr, bnd, (u0, j0)) := by
      simp [bhE2EGuard, bhBaseOpkOk, bhOpkAvailable, σ3, σ2, σ1, bnd, hdr, u0, j0]
    have hTest :
        (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.testSession (.sendNoOPK u0 i0))).run σ3.st =
        pure (.drKeyResp dk, { σ3.st with sessions := [{ sessEntry with tested := true }] }) := by
      simp [SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.pqxdhKeyIndImpl,
        SignalPqxdh.isKeyIndSessionTestable, σ3, σ2, σ1, SignalPqxdh.KeyIndState.empty,
        sessEntry, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
    have hRev :
        (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk u0 j0)).run
          { σ3.st with sessions := [{ sessEntry with tested := true }] } =
        pure (.spkSkResp spkSk,
          { σ3.st with
            spkBundles := [((0, 0), { bEntry with revealed := true })]
            sessions := [{ sessEntry with tested := true }] }) := by
      simp [SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.pqxdhKeyIndImpl,
        σ3, σ2, σ1, u0, j0, bEntry, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
    simp only [impl, bhE2EDrvImplWith, compositionLocalStart, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_monadLift, monadLift_self, bind_assoc,
      pure_bind, hGuard, hTest, hRev]
    refine bind_congr fun aliceCoins => ?_
    have hGuard' : bhE2EGuard
        { σ3 with st := { σ3.st with spkBundles := [((0, 0), { bEntry with revealed := true })],
                                     sessions := [{ sessEntry with tested := true }] } }
        (.sendNoOPK u0 i0) = some (hdr, bnd, (u0, j0)) := hGuard
    dsimp only [bhE2EFinishStartSpk]
    rw [hGuard']
    dsimp only
    rw [hrk, hck, hpqr, hSpkLen]
    rfl
  rw [h4, bind_assoc]
  simp only [pure_bind]
  rfl

/-! ## Part 4A: Unlinked multi-session composition attack (all `CompositionBaseScenario`s) -/

/-- Lift an `SM.Adversary` query into `composedSpec S ℓ (GhostState Bytes)` on instance `0`. -/
def liftSm0Impl (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (OracleComp (composedSpec S ℓ (GhostState Bytes))) := QueryImpl.mk fun q =>
  match q with
  | .inl n => query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inl n)))
  | .inr sq => query (spec := composedSpec S ℓ (GhostState Bytes)) (.inr ⟨0, sq⟩)

/-- Lift an `SM.Adversary` query into `unifSpec + bhTargetGameSpec S ℓ (BitVec 512)` on instance `0`. -/
def liftSm0TargetImpl (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))) := QueryImpl.mk fun q =>
  match q with
  | .inl n => query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n)
  | .inr sq => query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inr ⟨0, sq⟩))

private theorem liftSm0Impl_inl (S : SignalPqxdh.Setup) (ℓ : ℕ) (n : ℕ) :
    liftSm0Impl S ℓ (.inl n) = query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inl n))) := rfl

private theorem liftSm0Impl_inr (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    liftSm0Impl S ℓ (.inr sq) = query (spec := composedSpec S ℓ (GhostState Bytes)) (.inr ⟨0, sq⟩) := rfl

private theorem liftSm0TargetImpl_inr (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    liftSm0TargetImpl S ℓ (.inr sq) =
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inr ⟨0, sq⟩)) := rfl

private theorem modelReassoc_ki {S : SignalPqxdh.Setup} {ℓ : ℕ} (kq : SignalPqxdh.KeyIndQuery S) :
    modelReassoc (S := S) (ℓ := ℓ) (.inl (.inl (.inr kq))) =
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inl kq))) := rfl

private theorem modelReassoc_ctl {S : SignalPqxdh.Setup} {ℓ : ℕ} (cq : BHDRCtlQuery S) :
    modelReassoc (S := S) (ℓ := ℓ) (.inl (.inr cq)) =
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inr cq))) := rfl

private theorem modelReassoc_dr {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (dq : ℕ × (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    modelReassoc (S := S) (ℓ := ℓ) (.inr dq) =
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inr dq)) := rfl

private theorem modelAdvRun_liftSm0 {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (comp : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α) :
    simulateQ modelReassoc (simulateQ (liftSm0Impl S ℓ) comp) =
      simulateQ (liftSm0TargetImpl S ℓ) comp := by
  induction comp using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    have hq : simulateQ modelReassoc (liftSm0Impl S ℓ q) = liftSm0TargetImpl S ℓ q := by
      cases q <;> simp [liftSm0Impl, liftSm0TargetImpl, modelReassoc]
    rw [hq]
    refine bind_congr fun u => ih u

/-- Unlinked multi-session unbounded adversary (Part 4A): runs the 4-query self-session prefix on
principal `0`, wraps epoch-1 `transmit .A` into its canonical tag-3 `PreKeySignalMessage` for
`deliver .B`, and runs the lifted 26-query tail of `SessionAttack.sessionUnboundedAdv`. -/
noncomputable def composedUnboundedAdv4A {Pt : Type}
    (S : SignalPqxdh.Setup) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool := do
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  let r1 ← query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inr (.initPrin u0))))
  match r1 with
  | .initPrinResp _ _ =>
    let r2 ← query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inr (.genSPK u0 j0))))
    match r2 with
    | .bundleResp bnd =>
      let r3 ← query (spec := composedSpec S ℓ (GhostState Bytes))
        (.inl (.inl (.inr (.initiateNoOPK u0 i0 bnd))))
      match r3 with
      | .hdrResp hdr =>
        let r4 ← query (spec := composedSpec S ℓ (GhostState Bytes))
          (.inl (.inr (.startDR (.sendNoOPK u0 i0))))
        match r4 with
        | some 0 =>
          let c1? ← query (spec := composedSpec S ℓ (GhostState Bytes))
            (.inr ⟨0, .inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))⟩)
          let w1 := wirePrekey :: (bhExpectedPreKeyMsg (BitVec.ofNat 32 0) hdr (c1?.getD [])).bytes
          let _ ← query (spec := composedSpec S ℓ (GhostState Bytes))
            (.inr ⟨0, .inl (.inl (.inr (.B, w1)))⟩)
          simulateQ (liftSm0Impl S ℓ) (do
            let _ ← runRounds 10 .B (plain0 ℓ)
            sessionUnboundedTail C K Dh encT ℓ)
        | _ => return false
      | _ => return false
    | _ => return false
  | _ => return false

private theorem isQueryBoundP_direct_query_bind {ι : Type} {spec : OracleSpec ι} {α : Type}
    (q : spec.Domain) (cont : spec.Range q → OracleComp spec α)
    (P_q : spec.Domain → Prop) [DecidablePred P_q] (n : ℕ) :
    (query (spec := spec) q >>= cont).IsQueryBoundP P_q n ↔
      (¬ P_q q ∨ 0 < n) ∧ ∀ u, (cont u).IsQueryBoundP P_q (if P_q q then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P_q q cont n

private theorem isQueryBoundP_step_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P_q : spec.Domain → Prop} [DecidablePred P_q]
    (q : spec.Domain) (cont : spec.Range q → OracleComp spec α)
    (n m : ℕ) (_h0 : ¬ P_q q → n = 0) (h1 : P_q q → 1 ≤ n)
    (hcont : ∀ u, (cont u).IsQueryBoundP P_q m) :
    (query (spec := spec) q >>= cont).IsQueryBoundP P_q (n + m) := by
  rw [isQueryBoundP_direct_query_bind]
  by_cases hq : P_q q
  · have hn := h1 hq
    refine ⟨Or.inr (by omega), fun u => ?_⟩
    simp only [hq, ↓reduceIte]
    exact (hcont u).mono (by omega)
  · refine ⟨Or.inl hq, fun u => ?_⟩
    simp only [hq, ↓reduceIte]
    exact (hcont u).mono (by omega)

private theorem isQueryBoundP_simulateQ_liftSm0 {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (P_q : (composedSpec S ℓ (GhostState Bytes)).Domain → Prop) [DecidablePred P_q]
    (P_s : (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain → Prop)
    [DecidablePred P_s]
    (hInl : ∀ n, ¬ P_q (.inl (.inl (.inl n))))
    (hInr : ∀ sq, P_q (.inr ⟨0, sq⟩) → P_s (.inr sq))
    {comp : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α}
    {k : ℕ} (hcomp : comp.IsQueryBoundP P_s k) :
    (simulateQ (liftSm0Impl S ℓ) comp).IsQueryBoundP P_q k := by
  induction comp using OracleComp.inductionOn generalizing k with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hcomp
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      monadLift_self]
    cases q with
    | inl n =>
      dsimp only [liftSm0Impl]
      rw [isQueryBoundP_direct_query_bind]
      refine ⟨Or.inl (hInl n), fun u => ?_⟩
      simp only [hInl n, ↓reduceIte]
      exact (ih u (hcomp.2 u)).mono (by split_ifs <;> omega)
    | inr sq =>
      dsimp only [liftSm0Impl]
      rw [isQueryBoundP_direct_query_bind]
      by_cases hq : P_q (.inr ⟨0, sq⟩)
      · have hs : P_s (.inr sq) := hInr sq hq
        have hpos : 0 < k := hcomp.1.resolve_left (not_not.mpr hs)
        refine ⟨Or.inr hpos, fun u => ?_⟩
        simp only [hq, ↓reduceIte]
        have hu := hcomp.2 u
        simp only [hs, ↓reduceIte] at hu
        exact ih u hu
      · refine ⟨Or.inl hq, fun u => ?_⟩
        simp only [hq, ↓reduceIte]
        exact (ih u (hcomp.2 u)).mono (by split_ifs <;> omega)

private theorem isQueryBoundP_simulateQ_liftSm0_zero {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (P_q : (composedSpec S ℓ (GhostState Bytes)).Domain → Prop) [DecidablePred P_q]
    (hInl : ∀ n, ¬ P_q (.inl (.inl (.inl n))))
    (hInr : ∀ sq, ¬ P_q (.inr ⟨0, sq⟩))
    (comp : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α) :
    (simulateQ (liftSm0Impl S ℓ) comp).IsQueryBoundP P_q 0 := by
  induction comp using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      monadLift_self]
    cases q with
    | inl n =>
      rw [liftSm0Impl_inl, isQueryBoundP_direct_query_bind]
      exact ⟨Or.inl (hInl n), fun u => by simpa [hInl n] using ih u⟩
    | inr sq =>
      rw [liftSm0Impl_inr, isQueryBoundP_direct_query_bind]
      exact ⟨Or.inl (hInr sq), fun u => by simpa [hInr sq] using ih u⟩

private theorem sessionUnboundedTail_qb {Pt : Type}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SM.MakesAtMostQueries (sessionUnboundedTail C K Dh encT ℓ) 6 := by
  change (SM.corrQuery (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes) .A >>=
    fun stA11? => runRound .B (plain0 ℓ) >>= fun c12? => runRound .A (plain0 ℓ) >>= fun c13? =>
    SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none >>= fun c14? =>
    pure (recoverSessionBit C K Dh encT ℓ stA11? c12? c13? c14?)).IsQueryBoundP
      (fun x => x matches .inr _) 6
  unfold SM.corrQuery SM.challQuery
  rw [isQueryBoundP_direct_query_bind]
  refine ⟨Or.inr (by omega), fun _ => ?_⟩
  simp only [↓reduceIte]
  refine (isQueryBoundP_bind (n := 2) (m := 3) (runRound_qb (ℓ := ℓ) .B (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 2) (m := 1) (runRound_qb (ℓ := ℓ) .A (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  rw [isQueryBoundP_direct_query_bind]
  exact ⟨Or.inr (by omega), fun _ => by simp⟩

private theorem sessionUnboundedTail_honest {Pt : Type}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SMHonestSendCoins (sessionUnboundedTail C K Dh encT ℓ) := by
  change (SM.corrQuery (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes) .A >>=
    fun stA11? => runRound .B (plain0 ℓ) >>= fun c12? => runRound .A (plain0 ℓ) >>= fun c13? =>
    SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none >>= fun c14? =>
    pure (recoverSessionBit C K Dh encT ℓ stA11? c12? c13? c14?)).IsQueryBoundP
      (fun t => smChoosesCoins t = true) 0
  unfold SM.corrQuery SM.challQuery
  rw [isQueryBoundP_direct_query_bind]
  refine ⟨Or.inl (by simp [smChoosesCoins, smSpecChoosesCoins]), fun _ => ?_⟩
  simp only [smChoosesCoins, smSpecChoosesCoins, Bool.false_eq_true, ↓reduceIte]
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRound_honest (ℓ := ℓ) .B (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRound_honest (ℓ := ℓ) .A (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  rw [isQueryBoundP_direct_query_bind]
  exact ⟨Or.inl (by simp [smChoosesCoins, smSpecChoosesCoins]), fun _ => by
    simp [smChoosesCoins, smSpecChoosesCoins]⟩

private theorem tail26_qb {Pt : Type}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SM.MakesAtMostQueries
      ((runRounds 10 .B (plain0 ℓ) >>= fun _ => sessionUnboundedTail C K Dh encT ℓ) :
        OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) 26 := by
  have h1 : (runRounds 10 .B (plain0 ℓ)).IsQueryBoundP (fun x => x matches .inr _) 20 :=
    runRounds_qb (ℓ := ℓ) 10 .B (plain0 ℓ)
  have h2 : (sessionUnboundedTail C K Dh encT ℓ).IsQueryBoundP (fun x => x matches .inr _) 6 :=
    sessionUnboundedTail_qb C K Dh encT ℓ
  exact (isQueryBoundP_bind h1 fun _ _ => h2).mono (by omega)

private theorem tail26_honest {Pt : Type}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SMHonestSendCoins
      ((runRounds 10 .B (plain0 ℓ) >>= fun _ => sessionUnboundedTail C K Dh encT ℓ) :
        OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) := by
  unfold SMHonestSendCoins
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRounds_honest (ℓ := ℓ) 10 .B (plain0 ℓ))
    fun _ _ => sessionUnboundedTail_honest C K Dh encT ℓ).mono (by omega)

/-- `composedUnboundedAdv4A` satisfies `ModelAdversaryPerInstanceBounded` for any budget with
`3 ≤ b.q_total`, `3 ≤ b.q_on`, `1 ≤ qStart`, and `28 ≤ qs 0`. -/
theorem composedUnboundedAdv4A_bounded {Pt : Type}
    (S : SignalPqxdh.Setup) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqTot : 3 ≤ b.q_total) (hqOn : 3 ≤ b.q_on) (hqStart : 1 ≤ qStart) (hqs0 : 28 ≤ qs 0) :
    ModelAdversaryPerInstanceBounded
      (composedUnboundedAdv4A S C K Dh encT ℓ hNid hNrecv hNsend) b qStart qs := by
  have hSendTot : 1 ≤ S.N_send_tot := by
    unfold SignalPqxdh.Setup.N_send_tot SignalPqxdh.Setup.N_send_no_opk_tot
    have hmul : 1 ≤ S.N_id * S.N_send_no_opk := Nat.mul_pos hNid hNsend
    omega
  have hSumQs : 28 ≤ ∑ k ∈ Finset.range qStart, qs k := by
    have hmem : 0 ∈ Finset.range qStart := Finset.mem_range.mpr hqStart
    exact hqs0.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hStep : ∀ (P_q : (composedSpec S ℓ (GhostState Bytes)).Domain → Prop) [DecidablePred P_q]
      (n1 n2 n3 n4 n5 n6 nTail : ℕ)
      (h1 : ¬ P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → n1 = 0)
      (h2 : ¬ P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → n2 = 0)
      (h3 : ∀ bnd, ¬ P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → n3 = 0)
      (h4 : ¬ P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → n4 = 0)
      (h5 : ¬ P_q (.inr ⟨0, .inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))⟩) → n5 = 0)
      (h6 : ∀ w, ¬ P_q (.inr ⟨0, .inl (.inl (.inr (.B, w)))⟩) → n6 = 0)
      (h1' : P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → 1 ≤ n1)
      (h2' : P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → 1 ≤ n2)
      (h3' : ∀ bnd, P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → 1 ≤ n3)
      (h4' : P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → 1 ≤ n4)
      (h5' : P_q (.inr ⟨0, .inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))⟩) → 1 ≤ n5)
      (h6' : ∀ w, P_q (.inr ⟨0, .inl (.inl (.inr (.B, w)))⟩) → 1 ≤ n6)
      (hTail : (simulateQ (liftSm0Impl S ℓ)
        (do let _ ← runRounds 10 .B (plain0 ℓ); sessionUnboundedTail C K Dh encT ℓ)).IsQueryBoundP
        P_q nTail),
      (composedUnboundedAdv4A S C K Dh encT ℓ hNid hNrecv hNsend).IsQueryBoundP P_q
        (n1 + n2 + n3 + n4 + n5 + n6 + nTail) := by
    intro P_q _ n1 n2 n3 n4 n5 n6 nTail h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6' hTail
    unfold composedUnboundedAdv4A
    dsimp only
    rw [show n1 + n2 + n3 + n4 + n5 + n6 + nTail =
      n1 + (n2 + (n3 + (n4 + (n5 + (n6 + nTail))))) by omega]
    refine isQueryBoundP_step_add _ _ n1 _ h1 h1' fun r1 => ?_
    cases r1 with
    | initPrinResp ik0 _ =>
      dsimp only
      refine isQueryBoundP_step_add _ _ n2 _ h2 h2' fun r2 => ?_
      cases r2 with
      | bundleResp bnd =>
        dsimp only
        refine isQueryBoundP_step_add _ _ n3 _ (h3 bnd) (h3' bnd) fun r3 => ?_
        cases r3 with
        | hdrResp hdr =>
          dsimp only
          refine isQueryBoundP_step_add _ _ n4 _ h4 h4' fun r4 => ?_
          cases r4 with
          | none => simp
          | some idx =>
            cases idx with
            | succ _ => simp
            | zero =>
              refine isQueryBoundP_step_add _ _ n5 _ h5 h5' fun c1? => ?_
              refine isQueryBoundP_step_add _ _ n6 _ (h6 _) (h6' _) fun _ => hTail
        | _ => simp
      | _ => simp
    | _ => simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hStep _ 0 0 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 0 0 1 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (by simp) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp) (fun _ _ => le_rfl) (by simp) (by simp)
      (by simp) (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 0 0 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)
      (by simp) (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)
      (by simp) (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp)
      (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)
      (by simp) (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · exact (hStep _ 0 0 0 0 1 1 26 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ => le_rfl)
      (fun _ _ => le_rfl)
      (isQueryBoundP_simulateQ_liftSm0 _ (fun q => q.isRight = true) (by simp) (fun _ _ => rfl)
        (tail26_qb C K Dh encT ℓ))).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp)
      (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)
      (by simp) (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp) (by simp) _)).mono (by omega)
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact (hStep _ 0 0 0 0 1 1 26 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery]) (fun _ => le_rfl)
        (fun _ _ => le_rfl)
        (isQueryBoundP_simulateQ_liftSm0 _ (fun q => q.isRight = true)
          (by simp [composedIsInstQuery]) (fun _ _ => rfl)
          (tail26_qb C K Dh encT ℓ))).mono (by omega)
    · have hne : (0 == k) = false := beq_false_of_ne (Ne.symm hk0)
      exact (hStep _ 0 0 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ _ => rfl) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery, hne])
        (by simp [composedIsInstQuery, hne])
        (isQueryBoundP_simulateQ_liftSm0_zero _ (by simp [composedIsInstQuery])
          (by simp [composedIsInstQuery, hne]) _)).mono (by omega)

/-- `composedUnboundedAdv4A` uses honest uniform SPQR send coins (`ModelHonestSendCoins`). -/
theorem composedUnboundedAdv4A_honest {Pt : Type}
    (S : SignalPqxdh.Setup) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    ModelHonestSendCoins (composedUnboundedAdv4A S C K Dh encT ℓ hNid hNrecv hNsend) := by
  unfold ModelHonestSendCoins ComposedHonestSendCoins composedUnboundedAdv4A
  dsimp only
  rw [isQueryBoundP_direct_query_bind]
  refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r1 => ?_⟩
  cases r1 with
  | initPrinResp _ _ =>
    simp only [Nat.zero_sub, ite_self]
    rw [isQueryBoundP_direct_query_bind]
    refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r2 => ?_⟩
    cases r2 with
    | bundleResp bnd =>
      simp only [Nat.zero_sub, ite_self]
      rw [isQueryBoundP_direct_query_bind]
      refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r3 => ?_⟩
      cases r3 with
      | hdrResp hdr =>
        simp only [Nat.zero_sub, ite_self]
        rw [isQueryBoundP_direct_query_bind]
        refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r4 => ?_⟩
        cases r4 with
        | none => simp
        | some idx =>
          cases idx with
          | succ _ => simp
          | zero =>
            simp only [Nat.zero_sub, ite_self]
            rw [isQueryBoundP_direct_query_bind]
            refine ⟨Or.inl (by simp [composedChoosesCoins]), fun c1? => ?_⟩
            simp only [Nat.zero_sub, ite_self]
            rw [isQueryBoundP_direct_query_bind]
            refine ⟨Or.inl (by simp [composedChoosesCoins]), fun _ => ?_⟩
            simp only [Nat.zero_sub, ite_self]
            exact isQueryBoundP_simulateQ_liftSm0 _ (fun t => smChoosesCoins t = true)
              (by simp [composedChoosesCoins])
              (fun sq hsq => by
                rcases sq with ((((⟨_, _, r⟩ | ⟨_, _, _, r⟩) | _) | _) | _) <;>
                  simp [composedChoosesCoins, smChoosesCoins, smSpecChoosesCoins] at hsq ⊢ <;>
                  exact hsq)
              (tail26_honest C K Dh encT ℓ)
      | _ => simp
    | _ => simp
  | _ => simp

/-! ### Simulation equivalence between `bhE2EDrvImplWith` (instance 0) and `SM.oracleImplR` -/

private theorem oracleImplR_preserves_b {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg Coins C).Domain) (gs : GameState St Msg C)
    (z : (SM.spec St Msg Coins C).Range q × GameState St Msg C)
    (hz : z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run gs)) :
    z.2.b = gs.b := by
  rcases q with ((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change z ∈ support ((transmitR sm Δ qep cfg (P, m, r)).run gs) at hz
    unfold transmitR transmitImpl at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hz
        obtain ⟨⟨⟨coins, bad⟩, s'⟩, hsam, hz⟩ := hz
        obtain ⟨_, hs'⟩ := mem_support_run_monadLift_stateT (samIfNec r) gs _ hsam
        rw [hs'] at hz
        cases hEp : gs.epMgmt Δ qep P bad with
        | none =>
          rw [hEp] at hz
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
        | some s₁ =>
          have hb1 : s₁.b = gs.b := by
            unfold GameState.epMgmt at hEp
            split_ifs at hEp <;> cases hEp <;> simp [GameState.leak]
          rw [hEp] at hz
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          simpa [GameState.record] using hb1
  · change z ∈ support ((challR sm Δ qep cfg (P, m0, m1, r)).run gs) at hz
    unfold challR SM.challImpl at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hSend : !cfg.sendOK gs P with
    | true =>
      simp only [hSend, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    | false =>
      simp only [hSend, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      cases hWin : gs.win with
      | true =>
        simp only [hWin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
      | false =>
        simp only [hWin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          MonadAttach.mem_support_bind] at hz
        obtain ⟨⟨⟨coins, bad⟩, s'⟩, hsam, hz⟩ := hz
        obtain ⟨_, hs'⟩ := mem_support_run_monadLift_stateT (samIfNec r) gs _ hsam
        rw [hs'] at hz
        cases hEp : gs.epMgmt Δ qep P bad with
        | none =>
          rw [hEp] at hz
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
        | some s₁ =>
          have hb1 : s₁.b = gs.b := by
            unfold GameState.epMgmt at hEp
            split_ifs at hEp <;> cases hEp <;> simp [GameState.leak]
          rw [hEp] at hz
          dsimp only at hz
          cases hguard : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) with
          | true =>
            simp only [hguard, ↓reduceIte, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz; rfl
          | false =>
            simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            simpa [GameState.record] using hb1
  · change z ∈ support ((deliverR sm cfg (P, c)).run gs) at hz
    unfold deliverR at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · cases hF : gs.inTransit P.other c with
      | none =>
        rw [hF] at hz
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      | some r =>
        rw [hF] at hz
        simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hz
        obtain ⟨⟨rc, s'⟩, hrc, hz⟩ := hz
        obtain ⟨_, hs'⟩ := mem_support_run_monadLift_stateT ($ᵗ RCoins) gs _ hrc
        rw [hs'] at hz
        cases hr : sm.receive (gs.st P) c rc with
        | none =>
          simp only [hr] at hz
          split_ifs at hz <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl)
        | some v =>
          rcases v with ⟨st', t', i', m'⟩
          simp only [hr] at hz
          split_ifs at hz <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl)
  · change z ∈ support ((injectR sm Δ qep cfg (P, c)).run gs) at hz
    unfold injectR at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hz
      obtain ⟨⟨rc, s'⟩, hrc, hz⟩ := hz
      obtain ⟨_, hs'⟩ := mem_support_run_monadLift_stateT ($ᵗ RCoins) gs _ hrc
      rw [hs'] at hz
      cases hr : sm.receive (gs.st P) c rc with
      | none =>
        simp only [hr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      | some v =>
        rcases v with ⟨st', t', i', m'⟩
        simp only [hr] at hz
        split_ifs at hz <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl)
  · change z ∈ support ((corrR cfg P).run gs) at hz
    unfold corrR at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz; subst hz; rfl

private theorem bhUnpackSmResp_pack {ℓ : ℕ} {PQC : Type}
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain)
    (r : (SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range sq) :
    bhUnpackSmResp sq (bhPackSmResp sq r) = r := by
  rcases sq with ((((_ | _) | _) | _) | _) <;> rfl

/-- Post-accept single SM query equivalence on instance `0` of `BHE2EDrvState`: when
`im.bobAccepted = true`, `im.ikACorrAtAccept = false`, and no `deliver`/`inject` passes a tag-3
`PreKeySignalMessage`, `bhE2EDrvImplWith` steps `d.gs` identically to `SM.oracleImplR` while
leaving all other fields of `σ` unchanged. -/
private theorem bhE2E_step_postAccept {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hInsts : σ.insts = [{ d with gs := some gs }])
    (hMeta : σ.instMeta = [im])
    (hClean : bhE2EDrvInstClean σ 0 = true)
    (hAcc : im.bobAccepted = true)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hNoPk : match sq with
      | .inl (.inl (.inr (_, c))) => bhDecodePreKeyMsgE c = none
      | .inl (.inr (_, c)) => bhDecodePreKeyMsgE c = none
      | _ => True) :
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    (bhE2EDrvImplWith P ki C K qep decT encT (.inr (.inr ⟨0, sq⟩))).run σ =
      (fun p : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
          GameState (GhostState Bytes) (Plain ℓ) Bytes =>
        (p.1, { σ with insts := [{ d with gs := some p.2 }] })) <$>
        (SM.oracleImplR sch 3 qep cfg sq).run gs := by
  intro spqr sch cfg
  unfold bhE2EDrvImplWith
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
  unfold bhE2EStepLocalSm
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hInsts, hMeta,
    List.getElem?_cons_zero, hAcc, Bool.false_and]
  rcases sq with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨P_r, c⟩) | ⟨P_r, c⟩) | _)
  · simp only [List.set_cons_zero, bind_assoc, pure_bind, bhUnpackSmResp_pack,
      map_eq_bind_pure_comp]; rfl
  · simp only [List.set_cons_zero, bind_assoc, pure_bind, bhUnpackSmResp_pack,
      map_eq_bind_pure_comp]; rfl
  · cases P_r with
    | A =>
      simp only [hNoPk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.set_cons_zero,
        bind_assoc, pure_bind, bhUnpackSmResp_pack, map_eq_bind_pure_comp]; rfl
    | B =>
      simp only [hNoPk, List.set_cons_zero, bind_assoc, pure_bind, bhUnpackSmResp_pack,
        map_eq_bind_pure_comp]; rfl
  · cases P_r with
    | A =>
      simp only [hNoPk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.set_cons_zero,
        bind_assoc, pure_bind, bhUnpackSmResp_pack, map_eq_bind_pure_comp]; rfl
    | B =>
      simp only [hNoPk, List.set_cons_zero, bind_assoc, pure_bind, bhUnpackSmResp_pack,
        map_eq_bind_pure_comp]; rfl
  · simp only [List.set_cons_zero, bind_assoc, pure_bind, bhUnpackSmResp_pack,
      map_eq_bind_pure_comp]; rfl

private theorem bhE2E_runRound_postAccept {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hInsts : σ.insts = [{ d with gs := some gs }])
    (hMeta : σ.instMeta = [im])
    (hClean : bhE2EDrvInstClean σ 0 = true)
    (hAcc : im.bobAccepted = true)
    (Q : Party) (m : Plain ℓ)
    (cont : Option Bytes × BHE2EDrvState S ℓ → ProbComp Bool) :
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let smImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
      SM.oracleImplR sch 3 qep cfg
    𝒟[(simulateQ (bhE2EDrvImplWith P ki C K qep decT encT)
        (simulateQ (liftSm0TargetImpl S ℓ) (runRound Q m))).run σ >>= cont] =
    𝒟[(simulateQ smImpl (runRound Q m)).run gs >>= fun p =>
        cont (p.1, { σ with insts := [{ d with gs := some p.2 }] })] := by
  intro spqr sch cfg smImpl
  unfold runRound SM.transmitQuery SM.deliverQuery
  simp only [simulateQ_bind, simulateQ_direct_query, liftSm0TargetImpl_inr, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  have hTx :
      (bhE2EDrvImplWith P ki C K qep decT encT
        (.inr (.inr ⟨0, .inl (.inl (.inl (.inl (Q, m, none))))⟩))).run σ =
      (fun p => (p.1, { σ with insts := [{ d with gs := some p.2 }] })) <$>
        (SM.oracleImplR sch 3 qep cfg (.inl (.inl (.inl (.inl (Q, m, none)))))).run gs :=
    bhE2E_step_postAccept P ki C K qep decT encT σ d im gs hInsts hMeta hClean hAcc _ trivial
  have hTxSm :
      (smImpl (.inr (.inl (.inl (.inl (.inl (Q, m, none))))))).run gs =
      (SM.oracleImplR sch 3 qep cfg (.inl (.inl (.inl (.inl (Q, m, none)))))).run gs := rfl
  rw [hTx, hTxSm, bind_map_left]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p hp => ?_
  have hNoPk : bhDecodePreKeyMsgE (p.1.getD []) = none := by
    rcases mem_support_transmitR_none sch 3 qep cfg gs Q m p hp with hnone | ⟨s₁, coins, hsome⟩
    · rw [hnone]; rfl
    · rw [hsome]
      exact bhDecodePreKeyMsgE_params_send_none (paramsIdsWithSpqr C spqr d.idA d.idB)
        (s₁.st Q) m.toList coins
  have hClean' : bhE2EDrvInstClean { σ with insts := [{ d with gs := some p.2 }] } 0 = true := by
    simpa [bhE2EDrvInstClean, hInsts, hMeta] using hClean
  have hDel := bhE2E_step_postAccept P ki C K qep decT encT
    { σ with insts := [{ d with gs := some p.2 }] } d im p.2 rfl hMeta hClean' hAcc
    (.inl (.inl (.inr (Q.other, p.1.getD [])))) hNoPk
  have hDelSm :
      (smImpl (.inr (.inl (.inl (.inr (Q.other, p.1.getD [])))))).run p.2 =
      (SM.oracleImplR sch 3 qep cfg (.inl (.inl (.inr (Q.other, p.1.getD []))))).run p.2 := rfl
  rw [hDel, hDelSm, bind_map_left]
  rfl

private theorem bhE2E_runRounds_postAccept {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (hAcc : im.bobAccepted = true) :
    ∀ (n : ℕ) (Q : Party) (m : Plain ℓ) (σ : BHE2EDrvState S ℓ)
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (cont : Unit × BHE2EDrvState S ℓ → ProbComp Bool),
      σ.insts = [{ d with gs := some gs }] →
      σ.instMeta = [im] →
      bhE2EDrvInstClean σ 0 = true →
      let spqr := spqrV1SessionUniformCoins C.F K
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let smImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
        SM.oracleImplR sch 3 qep cfg
      𝒟[(simulateQ (bhE2EDrvImplWith P ki C K qep decT encT)
          (simulateQ (liftSm0TargetImpl S ℓ) (runRounds n Q m))).run σ >>= cont] =
      𝒟[(simulateQ smImpl (runRounds n Q m)).run gs >>= fun p =>
          cont (p.1, { σ with insts := [{ d with gs := some p.2 }] })]
  | 0, Q, m, σ, gs, cont, hInsts, _, _ => by
    have hσ : ({ σ with insts := [{ d with gs := some gs }] } : BHE2EDrvState S ℓ) = σ := by
      cases σ; simp_all
    simp [runRounds, simulateQ_pure, hσ]
  | n + 1, Q, m, σ, gs, cont, hInsts, hMeta, hClean => by
    intro spqr sch cfg smImpl
    unfold runRounds
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    rw [bhE2E_runRound_postAccept P ki C K qep decT encT σ d im gs hInsts hMeta hClean hAcc Q m]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p _ => ?_
    have hClean' : bhE2EDrvInstClean { σ with insts := [{ d with gs := some p.2 }] } 0 = true := by
      simpa [bhE2EDrvInstClean, hInsts, hMeta] using hClean
    exact bhE2E_runRounds_postAccept P ki C K qep decT encT d im hAcc n Q.other m
      { σ with insts := [{ d with gs := some p.2 }] } p.2 cont rfl hMeta hClean'

private theorem bhE2E_tail_postAccept {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt]
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hInsts : σ.insts = [{ d with gs := some gs }])
    (hMeta : σ.instMeta = [im])
    (hClean : bhE2EDrvInstClean σ 0 = true)
    (hAcc : im.bobAccepted = true)
    (cont : Bool × BHE2EDrvState S ℓ → ProbComp Bool) :
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let smImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
      SM.oracleImplR sch 3 qep cfg
    𝒟[(simulateQ (bhE2EDrvImplWith P ki C K qep decT encT)
        (simulateQ (liftSm0TargetImpl S ℓ) (sessionUnboundedTail C K Dh encT ℓ))).run σ >>= cont] =
    𝒟[(simulateQ smImpl (sessionUnboundedTail C K Dh encT ℓ)).run gs >>= fun p =>
        cont (p.1, { σ with insts := [{ d with gs := some p.2 }] })] := by
  intro spqr sch cfg smImpl
  have hTailDef : sessionUnboundedTail C K Dh encT ℓ =
      (SM.corrQuery .A >>= fun stA11? =>
       runRound .B (plain0 ℓ) >>= fun c12? =>
       runRound .A (plain0 ℓ) >>= fun c13? =>
       SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none >>= fun c14? =>
       pure (recoverSessionBit C K Dh encT ℓ stA11? c12? c13? c14?)) := rfl
  rw [hTailDef]
  unfold SM.corrQuery SM.challQuery
  simp only [simulateQ_bind, simulateQ_direct_query, liftSm0TargetImpl_inr, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  have hCorr := bhE2E_step_postAccept P ki C K qep decT encT σ d im gs hInsts hMeta hClean hAcc
    (.inr .A) trivial
  have hCorrSm : (smImpl (.inr (.inr .A))).run gs =
      (SM.oracleImplR sch 3 qep cfg (.inr .A)).run gs := rfl
  rw [hCorr, hCorrSm, bind_map_left]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p1 _ => ?_
  dsimp only
  have hClean1 : bhE2EDrvInstClean { σ with insts := [{ d with gs := some p1.2 }] } 0 = true := by
    simpa [bhE2EDrvInstClean, hInsts, hMeta] using hClean
  rw [bhE2E_runRound_postAccept P ki C K qep decT encT
    { σ with insts := [{ d with gs := some p1.2 }] } d im p1.2 rfl hMeta hClean1 hAcc .B (plain0 ℓ)]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p2 _ => ?_
  dsimp only
  have hClean2 : bhE2EDrvInstClean { σ with insts := [{ d with gs := some p2.2 }] } 0 = true := by
    simpa [bhE2EDrvInstClean, hInsts, hMeta] using hClean
  rw [bhE2E_runRound_postAccept P ki C K qep decT encT
    { σ with insts := [{ d with gs := some p2.2 }] } d im p2.2 rfl hMeta hClean2 hAcc .A (plain0 ℓ)]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p3 _ => ?_
  dsimp only
  have hClean3 : bhE2EDrvInstClean { σ with insts := [{ d with gs := some p3.2 }] } 0 = true := by
    simpa [bhE2EDrvInstClean, hInsts, hMeta] using hClean
  have hCh := bhE2E_step_postAccept P ki C K qep decT encT
    { σ with insts := [{ d with gs := some p3.2 }] } d im p3.2 rfl hMeta hClean3 hAcc
    (.inl (.inl (.inl (.inr (.B, plain0 ℓ, plain1 ℓ, none))))) trivial
  have hChSm :
      (smImpl (.inr (.inl (.inl (.inl (.inr (.B, plain0 ℓ, plain1 ℓ, none))))))).run p3.2 =
      (SM.oracleImplR sch 3 qep cfg (.inl (.inl (.inl (.inr (.B, plain0 ℓ, plain1 ℓ, none)))))).run p3.2 := rfl
  rw [hCh, hChSm, bind_map_left]
  rfl

private theorem simulateQ_sm_preserves_b {Key St Msg Coins RCoins C α : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (comp : OracleComp (unifSpec + SM.spec St Msg Coins C) α) (gs : GameState St Msg C)
    (z : α × GameState St Msg C)
    (hz : z ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
          SM.oracleImplR sm Δ qep cfg) comp).run gs)) :
    z.2.b = gs.b := by
  induction comp using OracleComp.inductionOn generalizing gs with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | query_bind q cont ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      monadLift_self, StateT.run_bind, MonadAttach.mem_support_bind] at hz
    obtain ⟨w, hw, hz'⟩ := hz
    have hwb : w.2.b = gs.b := by
      cases q with
      | inl n =>
        change w ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
          fun u => pure (u, gs)) at hw
        rw [MonadAttach.mem_support_bind] at hw
        obtain ⟨_, _, hw'⟩ := hw
        simp only [support_pure, Set.mem_singleton_iff] at hw'
        subst hw'; rfl
      | inr sq => exact oracleImplR_preserves_b sm Δ qep cfg sq gs w hw
    exact (ih w.1 w.2 hz').trans hwb

/-- **Unbounded-adversary non-vacuity for Lemma 3a (`ModelSecureStandardModelReadable`).**
Holds for **every** `CompositionBaseScenario Pt S ℓ` (with *zero* link between `P` and `(C, K, Dh)`
and *zero* `δ_kem` hypothesis!) whenever `1 ≤ S.N_id`, `1 ≤ S.N_recv`, `1 ≤ S.N_send_no_opk`,
`0 < ℓ`, and `14 ≤ sc.qep`. Uses 3 online `KeyInd` queries, 1 `startDR` query, and 28 honest-coin
SM queries on session `0`. -/
theorem composed_unbounded_attack_unlinked {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [MainSecurity.BitCodec Pt] [Inhabited Pt]
    {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (sc : CompositionBaseScenario Pt S ℓ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep)
    (qp : MultiSessionQueryProfile)
    (hqTot : 3 ≤ qp.b.q_total) (hqOn : 3 ≤ qp.b.q_on) (hqStart : 1 ≤ qp.qStart)
    (hqs0 : 28 ≤ qp.qs 0) :
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      qp.BoundsModel A ∧
      ModelHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.composedAdvantage A := by
  let A := composedUnboundedAdv4A S sc.C sc.K sc.Dh sc.encT ℓ hNid hNrecv hNsend
  refine ⟨A,
    composedUnboundedAdv4A_bounded S sc.C sc.K sc.Dh sc.encT ℓ hNid hNrecv hNsend qp.b qp.qStart
      qp.qs hqTot hqOn hqStart hqs0,
    composedUnboundedAdv4A_honest S sc.C sc.K sc.Dh sc.encT ℓ hNid hNrecv hNsend, ?_⟩
  unfold CompositionBaseScenario.composedAdvantage ComposedAdvantage
  rw [composedExp_modelIface_eq]
  set P := sc.P
  set ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
  set impl := bhE2EDrvImplWith P ki sc.C sc.K sc.qep sc.decT sc.encT
  set cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) sc.decT sc.encT
  have hFalse :
      𝒟[bhE2EModelExp P ki sc.C sc.K sc.qep sc.decT sc.encT (modelAdvRun A)] {false} ≤
        60 * sc.δ_dh + 28 * sc.δ_spqr := by
    -- Rewrite `modelAdvRun A` into `selfSessionPrefixTarget >>= smBody`.
    let smBody :
        Option (SignalPqxdh.Bytes × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr) →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool := fun res =>
      match res with
      | none => pure false
      | some (_, _, hdr) => do
        let c1? ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inr ⟨0, .inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))⟩))
        let w1 := wirePrekey :: (bhExpectedPreKeyMsg (BitVec.ofNat 32 0) hdr (c1?.getD [])).bytes
        let _ ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inr ⟨0, .inl (.inl (.inr (.B, w1)))⟩))
        simulateQ (liftSm0TargetImpl S ℓ) (do
          let _ ← runRounds 10 .B (plain0 ℓ)
          sessionUnboundedTail sc.C sc.K sc.Dh sc.encT ℓ)
    have hAdvSplit : modelAdvRun A =
        selfSessionPrefixTarget S ℓ hNid hNrecv hNsend >>= smBody := by
      unfold modelAdvRun A composedUnboundedAdv4A selfSessionPrefixTarget smBody
      simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
      refine bind_congr fun r1 => ?_
      cases r1 with
      | initPrinResp _ _ =>
        simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
        refine bind_congr fun r2 => ?_
        cases r2 with
        | bundleResp _ =>
          simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
          refine bind_congr fun r3 => ?_
          cases r3 with
          | hdrResp _ =>
            simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ctl, bind_assoc]
            refine bind_congr fun r4 => ?_
            cases r4 with
            | none => simp [simulateQ_pure]
            | some idx =>
              cases idx with
              | succ _ => simp [simulateQ_pure]
              | zero =>
                simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_dr, pure_bind]
                refine bind_congr fun c1? => ?_
                simp only [modelAdvRun_liftSm0]
                rfl
          | _ => simp [simulateQ_pure]
        | _ => simp [simulateQ_pure]
      | _ => simp [simulateQ_pure]
    -- Unfold `bhE2EModelExp`, apply `selfSessionPrefix_evalDist`, and swap `b ← $ᵗ Bool` inside!
    let prefixSamp : ProbComp
        (SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes ×
         SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.DRKey ×
         BitVec 256) := do
      let secIKA0 ← SignalPqxdh.sampleScalar32
      let spkSk ← SignalPqxdh.sampleScalar32
      let rSpk ← SignalPqxdh.sampleRandom64
      let kemSeed ← SignalPqxdh.sampleRandom64
      let rPq ← SignalPqxdh.sampleRandom64
      let ekASk ← SignalPqxdh.sampleScalar32
      let kemCoins ← SignalPqxdh.sampleCoins32
      let drKeyRand ← SignalPqxdh.sampleDRKey96
      let aliceCoins ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      pure (secIKA0, spkSk, rSpk, kemSeed, rPq, ekASk, kemCoins, drKeyRand, aliceCoins)
    let smRunOf :
        Bool →
        (SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes ×
         SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.DRKey ×
         BitVec 256) → ProbComp Bool := fun b tup =>
      let (secIKA0, spkSk, rSpk, kemSeed, rPq, ekASk, kemCoins, drKeyRand, aliceCoins) := tup
      let pqspkPk := (P.kemKeyGen kemSeed).1
      let pqspkSk := (P.kemKeyGen kemSeed).2
      let ik0 := P.x25519Base secIKA0
      let spkPk := P.x25519Base spkSk
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
          spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
          opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
          pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
      let (ss, kemCt) := (P.kemEncaps pqspkPk kemCoins).getD ([], [])
      let hdr : SignalPqxdh.HandshakeHdr :=
        { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
          pqspkId := UInt32.ofNat 0, kemCt := kemCt }
      let σ4 := selfSessionDrvState S ℓ P sc.C sc.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
        pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b
      (simulateQ impl (smBody (some (ik0, bnd, hdr)))).run σ4 >>= fun res =>
        if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
        else pure (res.1 == b || bhE2EDrvWon res.2 b)
    have hExpEq :
        𝒟[bhE2EModelExp P ki sc.C sc.K sc.qep sc.decT sc.encT (modelAdvRun A)] =
        𝒟[prefixSamp >>= fun tup => ($ᵗ Bool : ProbComp Bool) >>= fun b => smRunOf b tup] := by
      rw [← OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) prefixSamp]
      unfold bhE2EModelExp
      rw [hAdvSplit]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun b _ => ?_
      simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
      have hPref := selfSessionPrefix_evalDist P sc.hWF.toWellFormedPrimitivesδ sc.C sc.K sc.qep
        sc.decT sc.encT hNid hNrecv hNsend b
        (fun opt σ =>
          (simulateQ impl (smBody opt)).run σ >>= fun res =>
            if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
            else pure (res.1 == b || bhE2EDrvWon res.2 b))
      simpa [prefixSamp, smRunOf, bind_assoc, pure_bind] using hPref
    rw [hExpEq]
    refine evalDist_bind_le_of_support prefixSamp _ false fun tup _ => ?_
    rcases tup with ⟨secIKA0, spkSk, rSpk, kemSeed, rPq, ekASk, kemCoins, drKeyRand, aliceCoins⟩
    set pqspkPk := (P.kemKeyGen kemSeed).1
    set pqspkSk := (P.kemKeyGen kemSeed).2
    set ik0 := P.x25519Base secIKA0
    set spkPk := P.x25519Base spkSk
    set ss := ((P.kemEncaps pqspkPk kemCoins).getD ([], [])).1
    set kemCt := ((P.kemEncaps pqspkPk kemCoins).getD ([], [])).2
    set dh1 := P.x25519 secIKA0 spkPk
    set dh2 := P.x25519 ekASk ik0
    set dh3 := P.x25519 ekASk spkPk
    set dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
    set id0 := bhIdKeyOf ik0
    set spkCoins := bhBytesWord spkSk
    set kS := bhKeySOf dk aliceCoins
    set spqr := spqrV1SessionUniformCoins sc.C.F sc.K
    set sch := sessionSchemeFixedSpk (paramsIdsWithSpqr sc.C spqr id0 id0) ℓ spkCoins
    set smFixed := fixedKeyScheme sch kS
    -- Show `($ᵗ Bool >>= fun b => smRunOf b tup)` has exact same distribution as
    -- `SM.gameR smFixed 3 sc.qep cfg (sessionUnboundedAdv sc.C sc.K sc.Dh sc.encT ℓ)`!
    have hGameEq :
        𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
            smRunOf b (secIKA0, spkSk, rSpk, kemSeed, rPq, ekASk, kemCoins, drKeyRand, aliceCoins)] =
        𝒟[SM.gameR smFixed 3 sc.qep cfg (sessionUnboundedAdv sc.C sc.K sc.Dh sc.encT ℓ)] := by
      unfold SM.gameR SM.runR
      simp only [bind_assoc, smFixed, oracleImplR_fixedKey]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun b _ => ?_
      have hInit : ∀ x : Fin 1, SM.initState (fixedKeyScheme sch kS).sendPart x b =
          SM.initState sch.sendPart kS b :=
        fun _ => rfl
      simp only [hInit]
      symm
      rw [OracleComp.evalDist_bind_const ($ᵗ Fin 1)]
      symm
      set σ4 := selfSessionDrvState S ℓ P sc.C sc.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
        pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b
      set gs0 := SM.initState sch.sendPart kS b
      set hdr : SignalPqxdh.HandshakeHdr :=
        { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
          pqspkId := UInt32.ofNat 0, kemCt := kemCt }
      set d0 : BHModelInst S ℓ :=
        { sid := .sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩, hdr := hdr, idA := id0, idB := id0,
          spkCoins := spkCoins, gs := some gs0 }
      set im0 : ModelDriverInstanceMeta S :=
        { respPrin := some ⟨0, hNid⟩, respSpkIdx := some ⟨0, hNrecv⟩, instOpkId? := none }
      set im1 : ModelDriverInstanceMeta S := { im0 with bobAccepted := true, ikACorrAtAccept := false }
      set smImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
        SM.oracleImplR sch 3 sc.qep cfg
      have hFresh4 : allTestedSessionsFresh P σ4.st = true :=
        selfSessionDrvState_fresh S ℓ P sc.C sc.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
          pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b
      have hClean4 : bhE2EDrvInstClean σ4 0 = true := by
        simp [bhE2EDrvInstClean, σ4, selfSessionDrvState, bhDrvSessionInitPrin?]
      -- Unfold round 1 on BOTH sides (without unfolding `runRounds 10`!)
      dsimp only [smRunOf, smBody]
      have hAdvDef : sessionUnboundedAdv sc.C sc.K sc.Dh sc.encT ℓ =
          (runRound .A (plain0 ℓ) >>= fun _ =>
            runRounds 10 .B (plain0 ℓ) >>= fun _ =>
              sessionUnboundedTail sc.C sc.K sc.Dh sc.encT ℓ) := rfl
      rw [hAdvDef]
      unfold runRound SM.transmitQuery SM.deliverQuery
      simp only [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, bind_assoc, pure_bind]
      -- Step 1a: ep-1 `transmit .A (plain0 ℓ) none` on both sides!
      have hSendOK0 : cfg.sendOK gs0 .A = true := rfl
      set s₁0 : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
        { gs0 with epoch := Function.update gs0.epoch .A 1, idx := Function.update gs0.idx .A 0 }
      have hEp0 : gs0.epMgmt 3 sc.qep .A false = some s₁0 := by
        unfold GameState.epMgmt
        simp [s₁0, gs0, SM.initState, Party.sendsIn, show ¬ (sc.qep < 1) by omega]
      have hTxCore :
          (SM.oracleImplR sch 3 sc.qep cfg (.inl (.inl (.inl (.inl (.A, plain0 ℓ, none)))))).run gs0 =
          ($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
            let out := sch.send (s₁0.st .A) (plain0 ℓ) coins
            let gs₁ := s₁0.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ false
            pure (some out.2, gs₁) := by
        have h := transmitR_none_run sch 3 sc.qep cfg gs0 .A (plain0 ℓ) s₁0 hSendOK0 rfl hEp0
        simpa [s₁0, Function.update_self] using h
      have hTx1Sm :
          (smImpl (.inr (.inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))))).run gs0 =
          ($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
            let out := sch.send (s₁0.st .A) (plain0 ℓ) coins
            let gs₁ := s₁0.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ false
            pure (some out.2, gs₁) := hTxCore
      have hTx1 :
          (impl (.inr (.inr ⟨0, .inl (.inl (.inl (.inl (.A, plain0 ℓ, none))))⟩))).run σ4 =
          ($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
            let out := sch.send (s₁0.st .A) (plain0 ℓ) coins
            let gs₁ := s₁0.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ false
            pure (some out.2, { σ4 with insts := [{ d0 with gs := some gs₁ }] }) := by
        unfold impl bhE2EDrvImplWith
        simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        unfold bhE2EStepLocalSm
        simp only [hClean4, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show σ4.insts = [d0] from rfl, show σ4.instMeta = [im0] from rfl,
          List.getElem?_cons_zero, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and,
          show d0.gs = some gs0 from rfl, show d0.idA = id0 from rfl,
          show d0.idB = id0 from rfl, show d0.spkCoins = spkCoins from rfl,
          List.set_cons_zero]
        rw [show (2 + 1 : ℕ) = 3 from rfl,
          show sessionSchemeFixedSpk (paramsIdsWithSpqr sc.C (spqrV1SessionUniformCoins sc.C.F sc.K) id0 id0) ℓ spkCoins = sch from rfl,
          show configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) sc.decT sc.encT = cfg from rfl,
          hTxCore]
        simp only [bind_assoc, pure_bind, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, bhUnpackSmResp_pack]
      rw [hTx1, hTx1Sm, bind_assoc, bind_assoc]
      generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = sampCoins
      refine OracleComp.evalDist_bind_congr_of_support sampCoins _ _ fun coins _ => ?_
      simp only [pure_bind, Option.getD_some]
      set s₁ := s₁0
      set out := sch.send (s₁.st .A) (plain0 ℓ) coins
      set gs₁ := s₁.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ false
      set σ4a : BHE2EDrvState S ℓ := { σ4 with insts := [{ d0 with gs := some gs₁ }] }
      -- Step 1b: ep-1 `deliver .B w1` on LHS vs `deliver .B out.2` on RHS!
      set w1 := wirePrekey :: (bhExpectedPreKeyMsg (BitVec.ofNat 32 0) hdr out.2).bytes
      have hClean4a : bhE2EDrvInstClean σ4a 0 = true := by
        simpa [bhE2EDrvInstClean, σ4a, σ4, selfSessionDrvState] using hClean4
      have hIkACorr4a : bhE2EInstIkACorr σ4a
          { sid := d0.sid, hdr := hdr, idA := id0, idB := id0, spkCoins := spkCoins, gs := some gs₁ } = false := by
        simp [bhE2EInstIkACorr, σ4a, σ4, selfSessionDrvState, d0, bhDrvSessionInitPrin?]
      have hDel1 :
          (impl (.inr (.inr ⟨0, .inl (.inl (.inr (.B, w1)))⟩))).run σ4a =
          (fun p => (p.1, { σ4 with insts := [{ d0 with gs := some p.2 }], instMeta := [im1] })) <$>
            (SM.oracleImplR sch 3 sc.qep cfg (.inl (.inl (.inr (.B, out.2))))).run gs₁ := by
        unfold impl bhE2EDrvImplWith
        simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        unfold bhE2EStepLocalSm
        simp only [hClean4a, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show σ4a.insts = [{ d0 with gs := some gs₁ }] from rfl,
          show σ4a.instMeta = [im0] from rfl, List.getElem?_cons_zero,
          show im0.bobAccepted = false from rfl, bhIsBobRecvSMQuery,
          Bool.not_false, Bool.true_and,
          w1, bhDecodePreKeyMsgE_wirePrekey,
          show bhInitRegId d0.sid = BitVec.ofNat 32 0 from rfl,
          show d0.hdr = hdr from rfl,
          show d0.idA = id0 from rfl, show d0.idB = id0 from rfl,
          show d0.spkCoins = spkCoins from rfl,
          List.set_cons_zero]
        have hFind1 : gs₁.inTransit Party.B.other out.2 =
            some ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ := by
          simp [GameState.inTransit, gs₁, GameState.record, s₁, s₁0, gs0, SM.initState, Party.other]
        have hStB1 : gs₁.st .B = gs0.st .B := by
          simp [gs₁, GameState.record, s₁, s₁0]
        have hStA1 : s₁.st .A = gs0.st .A := rfl
        have hDelCore :
            (SM.oracleImplR sch 3 sc.qep cfg (.inl (.inl (.inr (.B, out.2))))).run gs₁ =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
              match sch.receive (gs₁.st .B) out.2 rc with
              | none =>
                if (cfg.base.deliverWin && cfg.must gs₁ .B ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩) = true then
                  pure (some .rejected, { gs₁ with win := true })
                else pure (some .rejected, gs₁)
              | some (st', t', i', m') =>
                if (cfg.base.deliverWin && cfg.must gs₁ .B ⟨⟨.A, 1, 1⟩, plain0 ℓ, out.2⟩ &&
                    !decide ((t', i', m') = (1, 1, plain0 ℓ))) = true then
                  pure (some (.accepted t' i' (if gs₁.chall.contains ⟨.A, 1, 1⟩ then none else some m')),
                    { (gs₁.accept .B st' ⟨.A, 1, 1⟩) with win := true })
                else
                  pure (some (.accepted t' i' (if gs₁.chall.contains ⟨.A, 1, 1⟩ then none else some m')),
                    gs₁.accept .B st' ⟨.A, 1, 1⟩) := by
          show (deliverR sch cfg (.B, out.2)).run gs₁ = _
          unfold deliverR
          simp only [StateT.run_bind, StateT.run_get, pure_bind,
            show gs₁.win = false from rfl, Bool.false_eq_true, ↓reduceIte,
            hFind1, run_monadLift_stateT, bind_assoc]
          refine bind_congr fun rc => ?_
          cases sch.receive (gs₁.st .B) out.2 rc with
          | none => dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure]
          | some v =>
            rcases v with ⟨st', t', i', m'⟩
            dsimp only
            split_ifs <;> simp [StateT.run_set]
        rw [show (2 + 1 : ℕ) = 3 from rfl,
          show sessionSchemeFixedSpk (paramsIdsWithSpqr sc.C (spqrV1SessionUniformCoins sc.C.F sc.K) id0 id0) ℓ spkCoins = sch from rfl,
          show configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) sc.decT sc.encT = cfg from rfl,
          show (bhExpectedPreKeyMsg (0#32) hdr out.2).inner = out.2 from rfl,
          hDelCore]
        simp only [hIkACorr4a, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          bind_assoc, pure_bind, map_eq_bind_pure_comp]
        refine bind_congr fun rc => ?_
        obtain ⟨msg1, _, _, hOutEq, _, _, _, _, hRecvSome⟩ :=
          ep1_send_and_receive_ok sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT id0 id0 ℓ sc.δ_dh
            sc.hGroupKem spkCoins kS b (plain0 ℓ) coins rc
        have hRecvIsSome : (sch.receive (gs₁.st .B) out.2 rc).isSome = true := by
          rw [hStB1]
          have hOut2 : out.2 = msg1.serialized := by simpa [out, hStA1] using hOutEq
          rwa [hOut2]
        rcases Option.isSome_iff_exists.mp hRecvIsSome with ⟨⟨stB', t', i', m'⟩, hRecvEq⟩
        simp only [hRecvEq]
        split_ifs <;> simp [bhUnpackSmResp, bhPackSmResp, bhIsBobAcceptSMResp, im0, im1, σ4a]
      have hDel1Sm :
          (smImpl (.inr (.inl (.inl (.inr (Party.A.other, out.2)))))).run gs₁ =
          (SM.oracleImplR sch 3 sc.qep cfg (.inl (.inl (.inr (.B, out.2))))).run gs₁ := rfl
      rw [hDel1, hDel1Sm, bind_map_left]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p1 hp1 => ?_
      have hb1 : p1.2.b = b := by
        have h := oracleImplR_preserves_b sch 3 sc.qep cfg (.inl (.inl (.inr (.B, out.2)))) gs₁ p1 hp1
        simpa [gs₁, GameState.record, s₁, s₁0, gs0, SM.initState] using h
      set σ4b : BHE2EDrvState S ℓ := { σ4 with insts := [{ d0 with gs := some p1.2 }], instMeta := [im1] }
      have hClean4b : bhE2EDrvInstClean σ4b 0 = true := by
        simp [bhE2EDrvInstClean, σ4b, σ4, selfSessionDrvState, d0, im1, im0, bhDrvSessionInitPrin?]
      -- Step 2: 10 rounds (`runRounds 10 .B (plain0 ℓ)`) + `sessionUnboundedTail` via postAccept!
      dsimp only
      rw [bhE2E_runRounds_postAccept P ki sc.C sc.K sc.qep sc.decT sc.encT d0 im1 rfl
        10 .B (plain0 ℓ) σ4b p1.2 _ rfl rfl hClean4b]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p2 hp2 => ?_
      dsimp only
      have hb2 : p2.2.b = b := (simulateQ_sm_preserves_b sch 3 sc.qep cfg _ p1.2 p2 hp2).trans hb1
      have hClean4c : bhE2EDrvInstClean { σ4b with insts := [{ d0 with gs := some p2.2 }] } 0 = true := by
        simpa [bhE2EDrvInstClean, σ4b] using hClean4b
      rw [bhE2E_tail_postAccept P ki sc.C sc.K sc.Dh sc.qep sc.decT sc.encT
        { σ4b with insts := [{ d0 with gs := some p2.2 }] } d0 im1 p2.2 rfl rfl hClean4c rfl]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p3 hp3 => ?_
      dsimp only
      have hb3 : p3.2.b = b := (simulateQ_sm_preserves_b sch 3 sc.qep cfg _ p2.2 p3 hp3).trans hb2
      have hFreshEnd : allTestedSessionsFresh P
          ({ σ4b with insts := [{ d0 with gs := some p3.2 }] }).st = true := hFresh4
      have hWonEnd : bhE2EDrvWon { σ4b with insts := [{ d0 with gs := some p3.2 }] } b = p3.2.win := by
        simp [bhE2EDrvWon, hb3]
      simp only [hFreshEnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWonEnd]
      rw [show (p3.1 == b) = (b == p3.1) by cases b <;> cases p3.1 <;> rfl]
    rw [hGameEq]
    exact session_fixedKey_false_le sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT id0 id0 ℓ sc.qep
      hℓpos hqep sc.δ_dh sc.δ_spqr sc.hGroupKem sc.hSpqrKem spkCoins kS
  have hBias := one_sub_two_mul_le_boolBias _ hFalse
  refine (le_of_eq ?_).trans hBias
  congr 1
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    show (2 : ℝ≥0∞) * 60 = 120 by norm_num,
    show (2 : ℝ≥0∞) * 28 = 56 by norm_num]

/-- Corollary of `composed_unbounded_attack_unlinked` for Lemma 3b's `CompositionScenario Pt S ℓ`. -/
theorem composed_unbounded_attack_unlinked_scenario {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [MainSecurity.BitCodec Pt] [Inhabited Pt]
    {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep)
    (qp : MultiSessionQueryProfile)
    (hqTot : 3 ≤ qp.b.q_total) (hqOn : 3 ≤ qp.b.q_on) (hqStart : 1 ≤ qp.qStart)
    (hqs0 : 28 ≤ qp.qs 0) :
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      qp.BoundsModel A ∧
      ModelHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.composedAdvantage A :=
  composed_unbounded_attack_unlinked (CompositionBaseScenario.ofScenario sc)
    hNid hNrecv hNsend hℓpos hqep qp hqTot hqOn hqStart hqs0

/-! ## Part 4B: Linked 5-query epoch-1 attack at `P = modelPrims X W` -/

/-- Unbounded epoch-1 challenge-bit recovery from `(ik0, bnd, hdr, c1?)`:
inverts `x25519Base` via `Classical.epsilon`, decapsulates `hdr.kemCt` via `bestKemSk`, derives
`dk`, inverts `msg1.senderRatchetKey` via `dhDlog`, runs Bob's initial SPQR V1 state on
`msg1.pqRatchet`, and AES-CBC decrypts `msg1.ciphertext`. -/
@[expose] noncomputable def recoverEpoch1Bit {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (ik0 : SignalPqxdh.Bytes) (bnd : SignalPqxdh.PreKeyBundleInput)
    (hdr : SignalPqxdh.HandshakeHdr) (c1? : Option Bytes) : Bool :=
  letI := Classical.propDecidable
  match c1? with
  | none => false
  | some c1 =>
    let ikSk := Classical.epsilon (fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = ik0)
    let ekSk := Classical.epsilon (fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = hdr.ekAPk)
    match P.kemDecaps (bestKemSk P bnd.pqspkB) hdr.kemCt with
    | none => false
    | some ss =>
      let dh1 := P.x25519 ikSk bnd.spkB
      let dh2 := P.x25519 ekSk bnd.ikB
      let dh3 := P.x25519 ekSk bnd.spkB
      let dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
      match SignalMessage.tryFrom protoSignalCodec c1 with
      | .error _ => false
      | .ok msg1 =>
        let ac' := dhDlog Dh encT msg1.senderRatchetKey
        let acPriv : PrivateKey := ⟨Ratchet.keyToBytesVec32 (clamp256 ac')⟩
        match rootCreateChain C (bhBytesWord dk.rootKey) ⟨u8Vec 32 bnd.spkB⟩ acPriv with
        | .error _ => false
        | .ok (_, ck1) =>
          match (spqrV1SessionUniformCoins C.F K).recv
              (spqrV1Init C.F K .b2a (bhBytesWord dk.pqrKey)) msg1.pqRatchet with
          | .error _ => false
          | .ok (_, salt1) =>
            let mk1 := (ck1.messageKeys C.F).generateKeys C.F salt1
            match aesCbcDecrypt C.D mk1.cipherKey mk1.iv msg1.ciphertext with
            | none => false
            | some pt => decide (pt = (plain1 ℓ).toList)

/-- 5-query epoch-1 target-spec adversary (`initPrin`, `genSPK`, `initiateNoOPK`, `startDR`,
`chall 0 .A`), shared by Lemma 3 (`ComposedAttack`) and Theorem 2 (`CliAttack`). -/
@[expose] noncomputable def epoch1TargetAdv {Pt : Type}
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool := do
  let res ← selfSessionPrefixTarget S ℓ hNid hNrecv hNsend
  match res with
  | none => return false
  | some (ik0, bnd, hdr) =>
    let c1? ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩))
    return recoverEpoch1Bit (modelPrims X W) W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?

/-- 5-query epoch-1 model-spec adversary (`composedSpec S ℓ (GhostState Bytes)`). -/
noncomputable def composedEpoch1Adv {Pt : Type}
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool := do
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  let r1 ← query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inr (.initPrin u0))))
  match r1 with
  | .initPrinResp ik0 _ =>
    let r2 ← query (spec := composedSpec S ℓ (GhostState Bytes)) (.inl (.inl (.inr (.genSPK u0 j0))))
    match r2 with
    | .bundleResp bnd =>
      let r3 ← query (spec := composedSpec S ℓ (GhostState Bytes))
        (.inl (.inl (.inr (.initiateNoOPK u0 i0 bnd))))
      match r3 with
      | .hdrResp hdr =>
        let r4 ← query (spec := composedSpec S ℓ (GhostState Bytes))
          (.inl (.inr (.startDR (.sendNoOPK u0 i0))))
        match r4 with
        | some 0 =>
          let c1? ← query (spec := composedSpec S ℓ (GhostState Bytes))
            (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)
          return recoverEpoch1Bit (modelPrims X W) W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?
        | _ => return false
      | _ => return false
    | _ => return false
  | _ => return false

private theorem modelAdvRun_composedEpoch1Adv {Pt : Type}
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    modelAdvRun (composedEpoch1Adv S X W Dh encT ℓ hNid hNrecv hNsend) =
      epoch1TargetAdv S X W Dh encT ℓ hNid hNrecv hNsend := by
  unfold modelAdvRun composedEpoch1Adv epoch1TargetAdv selfSessionPrefixTarget
  simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
  refine bind_congr fun r1 => ?_
  cases r1 with
  | initPrinResp _ _ =>
    simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
    refine bind_congr fun r2 => ?_
    cases r2 with
    | bundleResp _ =>
      simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ki, bind_assoc]
      refine bind_congr fun r3 => ?_
      cases r3 with
      | hdrResp _ =>
        simp only [simulateQ_bind, simulateQ_direct_query, modelReassoc_ctl, bind_assoc]
        refine bind_congr fun r4 => ?_
        cases r4 with
        | none => simp [simulateQ_pure]
        | some idx =>
          cases idx with
          | succ _ => simp [simulateQ_pure]
          | zero =>
            simp [modelReassoc_dr]
      | _ => simp [simulateQ_pure]
    | _ => simp [simulateQ_pure]
  | _ => simp [simulateQ_pure]

/-- Core epoch-1 failure probability bound: `bhE2EModelExp` (and equivalently `cliE2EExpWithKi true`)
running `epoch1TargetAdv` at `P = modelPrims X W` loses with probability at most `δ_kem`. -/
theorem bhE2EModelExp_epoch1_false_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (ℓ qep : ℕ) (δ_dh δ_kem : ℝ≥0∞)
    (hWF : SignalPqxdh.WellFormedPrimitivesδ (modelPrims X W))
    (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (hGroupKem : SessionGroupAndKemOK ℓ W.C W.Q.K Dh encPt encT decT δ_dh)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 1 ≤ qep) :
    let P := modelPrims X W
    𝒟[bhE2EModelExp P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT
        (epoch1TargetAdv S X W Dh encT ℓ hNid hNrecv hNsend)] {false} ≤ δ_kem := by
  intro P
  let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
  let impl := bhE2EDrvImplWith (ℓ := ℓ) P ki W.C W.Q.K qep decT encT
  let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
  unfold bhE2EModelExp epoch1TargetAdv
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine evalDist_bind_le_of_support ($ᵗ Bool : ProbComp Bool) _ false fun b _ => ?_
  have hPref := selfSessionPrefix_evalDist P hWF W.C W.Q.K qep decT encT hNid hNrecv hNsend b
    (fun opt σ =>
      (simulateQ impl (match opt with
        | none => pure false
        | some (ik0, bnd, hdr) => do
          let c1? ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
            (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩))
          pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?))).run σ >>= fun res =>
        if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
        else pure (res.1 == b || bhE2EDrvWon res.2 b))
  rw [hPref]
  refine evalDist_bind_le_of_support SignalPqxdh.sampleScalar32 _ false fun secIKA0 hSecSup => ?_
  have hSecLen : secIKA0.length = 32 := mem_support_sampleScalar32_length hSecSup
  refine evalDist_bind_le_of_support SignalPqxdh.sampleScalar32 _ false fun spkSk hSpkSup => ?_
  have hSpkLen : spkSk.length = 32 := mem_support_sampleScalar32_length hSpkSup
  refine evalDist_bind_le_of_support SignalPqxdh.sampleRandom64 _ false fun rSpk _ => ?_
  -- Pull `kemCoins ← sampleCoins32` next to `kemSeed ← sampleRandom64` so we match
  -- `evalDist_bestKemSk_fails_le_delta` directly!
  have hSwap1 :
      ∀ kemSeed,
        𝒟[SignalPqxdh.sampleRandom64 >>= fun rPq =>
          SignalPqxdh.sampleScalar32 >>= fun ekASk =>
          SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
          SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun aliceCoins =>
            let pqspkPk := (P.kemKeyGen kemSeed).1
            let pqspkSk := (P.kemKeyGen kemSeed).2
            let ik0 := P.x25519Base secIKA0
            let spkPk := P.x25519Base spkSk
            let bnd : SignalPqxdh.PreKeyBundleInput :=
              { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
                spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
                opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
                pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
            let (ss, kemCt) := (P.kemEncaps pqspkPk kemCoins).getD ([], [])
            let hdr : SignalPqxdh.HandshakeHdr :=
              { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
                pqspkId := UInt32.ofNat 0, kemCt := kemCt }
            (simulateQ impl
              (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)) >>=
                fun c1? => pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?))).run
              (selfSessionDrvState S ℓ P W.C W.Q.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
                pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b) >>= fun res =>
              if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
              else pure (res.1 == b || bhE2EDrvWon res.2 b)] {false} =
        𝒟[SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
          SignalPqxdh.sampleRandom64 >>= fun rPq =>
          SignalPqxdh.sampleScalar32 >>= fun ekASk =>
          SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun aliceCoins =>
            let pqspkPk := (P.kemKeyGen kemSeed).1
            let pqspkSk := (P.kemKeyGen kemSeed).2
            let ik0 := P.x25519Base secIKA0
            let spkPk := P.x25519Base spkSk
            let bnd : SignalPqxdh.PreKeyBundleInput :=
              { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
                spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
                opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
                pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
            let (ss, kemCt) := (P.kemEncaps pqspkPk kemCoins).getD ([], [])
            let hdr : SignalPqxdh.HandshakeHdr :=
              { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
                pqspkId := UInt32.ofNat 0, kemCt := kemCt }
            (simulateQ impl
              (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)) >>=
                fun c1? => pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?))).run
              (selfSessionDrvState S ℓ P W.C W.Q.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
                pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b) >>= fun res =>
              if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
              else pure (res.1 == b || bhE2EDrvWon res.2 b)] {false} := by
    intro kemSeed
    refine congrArg (fun (m : Measure Bool) => m {false}) ?_
    calc _ = 𝒟[SignalPqxdh.sampleRandom64 >>= fun rPq =>
                SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
                SignalPqxdh.sampleScalar32 >>= fun ekASk => _] := by
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rPq _ => ?_
              exact OracleComp.evalDist_bind_bind_swap _ _ _
      _ = _ := OracleComp.evalDist_bind_bind_swap _ _ _
  refine le_trans ?_ (evalDist_bestKemSk_fails_le_delta P δ_kem hKem)
  refine evalDist_bind_le_bind_of_support₂ SignalPqxdh.sampleRandom64 _ _ false true fun kemSeed _ => ?_
  rw [hSwap1 kemSeed]
  refine evalDist_bind_le_bind_of_support₂ SignalPqxdh.sampleCoins32 _ _ false true fun kemCoins hKemSup => ?_
  set pqspkPk := (P.kemKeyGen kemSeed).1
  set pqspkSk := (P.kemKeyGen kemSeed).2
  have hPqPkLen : pqspkPk.length = 1568 := (hWF.kemKeyGen_valid kemSeed).1
  have hKemLen : kemCoins.length = 32 := mem_support_sampleCoins32_length hKemSup
  have hEncSome := hWF.kemEncaps_isSome pqspkPk kemCoins hPqPkLen hKemLen
  rcases Option.isSome_iff_exists.mp hEncSome with ⟨⟨ss, kemCt⟩, hEncEq⟩
  have hEncEq' : P.kemEncaps pqspkPk kemCoins = some (ss, kemCt) := hEncEq
  by_cases hDec : P.kemDecaps (bestKemSk P pqspkPk) kemCt = some ss
  · -- Decapsulation succeeds: `recoverEpoch1Bit` returns `b` deterministically!
    have hZero :
        𝒟[SignalPqxdh.sampleRandom64 >>= fun rPq =>
          SignalPqxdh.sampleScalar32 >>= fun ekASk =>
          SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun aliceCoins =>
            let ik0 := P.x25519Base secIKA0
            let spkPk := P.x25519Base spkSk
            let bnd : SignalPqxdh.PreKeyBundleInput :=
              { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
                spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
                opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
                pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
            let hdr : SignalPqxdh.HandshakeHdr :=
              { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
                pqspkId := UInt32.ofNat 0, kemCt := kemCt }
            (simulateQ impl
              (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)) >>=
                fun c1? => pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?))).run
              (selfSessionDrvState S ℓ P W.C W.Q.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
                pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b) >>= fun res =>
              if !allTestedSessionsFresh P res.2.st then $ᵗ Bool
              else pure (res.1 == b || bhE2EDrvWon res.2 b)] {false} ≤ 0 := by
      refine evalDist_bind_le_of_support _ _ false fun rPq _ => ?_
      refine evalDist_bind_le_of_support _ _ false fun ekASk hEkSup => ?_
      have hEkLen : ekASk.length = 32 := mem_support_sampleScalar32_length hEkSup
      refine evalDist_bind_le_of_support _ _ false fun drKeyRand _ => ?_
      refine evalDist_bind_le_of_support ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _ false fun aliceCoins _ => ?_
      set ik0 := P.x25519Base secIKA0
      set spkPk := P.x25519Base spkSk
      set bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := ik0, spkId := UInt32.ofNat 0, spkB := spkPk,
          spkSig := P.sigSign secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk,
          opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := pqspkPk,
          pqspkSig := P.sigSign secIKA0 (SignalPqxdh.encodeKEM pqspkPk) rPq }
      set hdr : SignalPqxdh.HandshakeHdr :=
        { ikAPk := ik0, ekAPk := P.x25519Base ekASk, spkId := UInt32.ofNat 0, opkId? := none,
          pqspkId := UInt32.ofNat 0, kemCt := kemCt }
      set σ4 := selfSessionDrvState S ℓ P W.C W.Q.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
        pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b
      set dh1 := P.x25519 secIKA0 spkPk
      set dh2 := P.x25519 ekASk ik0
      set dh3 := P.x25519 ekASk spkPk
      set dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)
      set id0 := bhIdKeyOf ik0
      set spkCoins := bhBytesWord spkSk
      set kS := bhKeySOf dk aliceCoins
      set spqr := spqrV1SessionUniformCoins W.C.F W.Q.K
      set sch := sessionSchemeFixedSpk (paramsIdsWithSpqr W.C spqr id0 id0) ℓ spkCoins
      set gs0 := SM.initState sch.sendPart kS b
      set mb := if b then plain1 ℓ else plain0 ℓ
      -- Unfold `chall 0 (.A, plain0 ℓ, plain1 ℓ, none)`.
      have hClean4 : bhE2EDrvInstClean σ4 0 = true := by
        simp [bhE2EDrvInstClean, σ4, selfSessionDrvState, bhDrvSessionInitPrin?]
      have hFresh4 : allTestedSessionsFresh P σ4.st = true :=
        selfSessionDrvState_fresh S ℓ P W.C W.Q.K hNid hNrecv hNsend secIKA0 spkSk rSpk pqspkPk
          pqspkSk rPq ekASk ss kemCt drKeyRand aliceCoins b
      set s₁0 : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
        { gs0 with epoch := Function.update gs0.epoch .A 1, idx := Function.update gs0.idx .A 0 }
      have hEp0 : gs0.epMgmt 3 qep .A false = some s₁0 := by
        unfold GameState.epMgmt
        simp [s₁0, gs0, SM.initState, Party.sendsIn, show ¬ (qep < 1) by omega]
      have hSafe0 : s₁0.safeCh 3 .A = true := by
        simp [s₁0, gs0, SM.initState, GameState.safeCh, healedBy]
      have hAllow0 : cfg.base.challAllowedIn (s₁0.epoch .A) = true := rfl
      set d0 : BHModelInst S ℓ :=
        { sid := .sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩, hdr := hdr, idA := id0, idB := id0,
          spkCoins := spkCoins, gs := some gs0 }
      set im0 : ModelDriverInstanceMeta S :=
        { respPrin := some ⟨0, hNid⟩, respSpkIdx := some ⟨0, hNrecv⟩, instOpkId? := none }
      have hChRun :
          (simulateQ impl
            (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
              (.inr (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)) >>=
              fun c1? => pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr c1?))).run σ4 =
          ($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
            let out := sch.send (s₁0.st .A) mb coins
            let gs₁ := s₁0.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, mb, out.2⟩ true
            pure (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr (some out.2),
              { σ4 with insts := [{ d0 with gs := some gs₁ }] }) := by
        have hChCore :
            (SM.oracleImplR sch 3 qep cfg
              (.inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none)))))).run gs0 =
            ($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
              let out := sch.send (s₁0.st .A) mb coins
              let gs₁ := s₁0.record 3 .A out.1 ⟨⟨.A, 1, 1⟩, mb, out.2⟩ true
              pure (some out.2, gs₁) := by
          have h := challR_none_run sch 3 qep cfg gs0 .A (plain0 ℓ) (plain1 ℓ) s₁0 rfl rfl hEp0
            hSafe0 hAllow0
          have hEp1 : s₁0.epoch .A = 1 := Function.update_self .A 1 gs0.epoch
          have hIdx1 : s₁0.idx .A = 0 := Function.update_self .A 0 gs0.idx
          have hMsg : (cfg.base.challMsg 1).getD (if gs0.b then plain1 ℓ else plain0 ℓ) = mb := rfl
          rw [hEp1, hIdx1, hMsg] at h
          exact h
        simp only [simulateQ_bind, simulateQ_direct_query, simulateQ_pure, StateT.run_bind,
          StateT.run_pure]
        unfold impl bhE2EDrvImplWith
        simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        unfold bhE2EStepLocalSm
        simp only [hClean4, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show σ4.insts = [d0] from rfl, show σ4.instMeta = [im0] from rfl,
          List.getElem?_cons_zero, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and,
          show d0.gs = some gs0 from rfl, show d0.idA = id0 from rfl,
          show d0.idB = id0 from rfl, show d0.spkCoins = spkCoins from rfl,
          List.set_cons_zero]
        rw [show (2 + 1 : ℕ) = 3 from rfl,
          show sessionSchemeFixedSpk (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) id0 id0) ℓ spkCoins = sch from rfl,
          show configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT = cfg from rfl,
          hChCore]
        simp only [bind_assoc, pure_bind, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, bhUnpackSmResp_pack]
      dsimp only
      rw [hChRun, bind_assoc]
      generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = sampCoins
      refine evalDist_bind_le_of_support sampCoins _ false fun coins _ => ?_
      simp only [pure_bind, hFresh4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Prove `recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr (some out.2) = b`!
      obtain ⟨msg1, pqrB', salt1, hOutEq, hTry1, hPk1, hRecv1, hAes1, _⟩ :=
        ep1_send_and_receive_ok W.C W.Q.K Dh encPt encT decT id0 id0 ℓ δ_dh hGroupKem spkCoins kS b
          mb coins 0#256
      have hRec : recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr
          (some (sch.send (gs0.st .A) mb coins).2) = b := by
        rw [hOutEq]
        unfold recoverEpoch1Bit
        dsimp only
        -- Show `dh1`, `dh2`, `dh3` match via `hWF.x25519_congr_of_base_eq`!
        set ikSk' := Classical.epsilon (fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = ik0)
        set ekSk' := Classical.epsilon (fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = hdr.ekAPk)
        have hIkSpec : ikSk'.length = 32 ∧ P.x25519Base ikSk' = ik0 :=
          Classical.epsilon_spec (p := fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = ik0)
            ⟨secIKA0, hSecLen, rfl⟩
        have hEkSpec : ekSk'.length = 32 ∧ P.x25519Base ekSk' = hdr.ekAPk :=
          Classical.epsilon_spec (p := fun x : SignalPqxdh.Bytes => x.length = 32 ∧ P.x25519Base x = hdr.ekAPk)
            ⟨ekASk, hEkLen, rfl⟩
        have hOnSpk : SignalPqxdh.onCurveKey P spkPk := Or.inl (hWF.canon_base spkSk)
        have hOnIk : SignalPqxdh.onCurveKey P ik0 := Or.inl (hWF.canon_base secIKA0)
        have hDh1 : P.x25519 ikSk' bnd.spkB = dh1 :=
          hWF.x25519_congr_of_base_eq ikSk' secIKA0 spkPk hIkSpec.1 hSecLen hOnSpk hIkSpec.2
        have hDh2 : P.x25519 ekSk' bnd.ikB = dh2 :=
          hWF.x25519_congr_of_base_eq ekSk' ekASk ik0 hEkSpec.1 hEkLen hOnIk hEkSpec.2
        have hDh3 : P.x25519 ekSk' bnd.spkB = dh3 :=
          hWF.x25519_congr_of_base_eq ekSk' ekASk spkPk hEkSpec.1 hEkLen hOnSpk hEkSpec.2
        -- Show `rootCreateChain` matches `pr1`!
        set ac' := dhDlog Dh encT msg1.senderRatchetKey
        have hDlogPub : Dh.dh ac' Dh.base = Dh.dh aliceCoins Dh.base := by
          have hspec : encT (Dh.dh ac' Dh.base) = msg1.senderRatchetKey :=
            Classical.epsilon_spec (p := fun x : BitVec 256 => encT (Dh.dh x Dh.base) = msg1.senderRatchetKey)
              ⟨aliceCoins, hPk1.symm⟩
          rw [hPk1] at hspec
          exact encT_injective hGroupKem.x25519_realizes hspec
        have hSpkPub : (⟨u8Vec 32 bnd.spkB⟩ : PublicKey) = encT (Dh.dh spkCoins Dh.base) := by
          rw [← KeyPair_generate_publicKey hGroupKem.x25519_realizes spkCoins]
          exact (keyPair_generate_bhBytesWord_pub X W spkSk hSpkLen).symm
        set pr1 := Ratchet.rootKdf W.C.F kS.1.1 (encPt (Dh.dh kS.2.1 (Dh.dh spkCoins Dh.base)))
        have hRcc : rootCreateChain W.C (bhBytesWord dk.rootKey) ⟨u8Vec 32 bnd.spkB⟩
            ⟨Ratchet.keyToBytesVec32 (clamp256 (dhDlog Dh encT msg1.senderRatchetKey))⟩ =
            .ok (pr1.1, ⟨pr1.2, 0⟩) := by
          change rootCreateChain W.C (bhBytesWord dk.rootKey) ⟨u8Vec 32 bnd.spkB⟩
            ⟨Ratchet.keyToBytesVec32 (clamp256 ac')⟩ = .ok (pr1.1, ⟨pr1.2, 0⟩)
          have hpriv : (⟨Ratchet.keyToBytesVec32 (clamp256 ac')⟩ : PrivateKey) =
              (KeyPair.generate W.C ac').privateKey :=
            (KeyPair_generate_privateKey W.C ac').symm
          rw [hpriv, hSpkPub, KeyPair_generate_privateKey W.C ac',
            rootCreateChain_encT hGroupKem.x25519_realizes
              (dh_base_ne_zero hGroupKem.x25519_realizes spkCoins) (bhBytesWord dk.rootKey) ac']
          have hdh : Dh.dh ac' (Dh.dh spkCoins Dh.base) = Dh.dh aliceCoins (Dh.dh spkCoins Dh.base) := by
            calc Dh.dh ac' (Dh.dh spkCoins Dh.base)
                = Dh.dh spkCoins (Dh.dh ac' Dh.base) := hGroupKem.dh_commutes ac' spkCoins
              _ = Dh.dh spkCoins (Dh.dh aliceCoins Dh.base) := by rw [hDlogPub]
              _ = Dh.dh aliceCoins (Dh.dh spkCoins Dh.base) := (hGroupKem.dh_commutes aliceCoins spkCoins).symm
          simp only [pr1, kS, bhKeySOf, hdh]
        have hDec' : P.kemDecaps (bestKemSk P bnd.pqspkB) hdr.kemCt = some ss := hDec
        rw [hDec']
        dsimp only
        rw [show P.x25519 (Classical.epsilon fun x => x.length = 32 ∧ P.x25519Base x = ik0) bnd.spkB = dh1 from hDh1,
          show P.x25519 (Classical.epsilon fun x => x.length = 32 ∧ P.x25519Base x = hdr.ekAPk) bnd.ikB = dh2 from hDh2,
          show P.x25519 (Classical.epsilon fun x => x.length = 32 ∧ P.x25519Base x = hdr.ekAPk) bnd.spkB = dh3 from hDh3,
          show P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss) = dk from rfl,
          hTry1]
        dsimp only
        rw [hRcc]
        dsimp only
        rw [show bhBytesWord dk.pqrKey = kS.2.2 from rfl, hRecv1]
        dsimp only
        rw [hAes1]
        cases b
        · simp [mb, plain0_ne_plain1 hℓpos]
        · simp [mb]
      have hEvalTrue :
          (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr
            (some (sch.send (s₁0.st .A) mb coins).2) == b) = true := by
        change (recoverEpoch1Bit P W.C W.Q.K Dh encT ℓ ik0 bnd hdr
          (some (sch.send (gs0.st .A) mb coins).2) == b) = true
        rw [hRec]; exact beq_self_eq_true b
      simp only [hEvalTrue, Bool.true_or, evalDist_pure,
        Measure.dirac_apply' _ (MeasurableSet.singleton false),
        Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)), le_refl]
    dsimp only
    rw [hEncEq']
    exact hZero.trans zero_le
  · -- Decapsulation fails: `kemSkFailsOn = true`, so RHS is `1 ≥ LHS`!
    have hFail : kemSkFailsOn P pqspkPk (bestKemSk P pqspkPk) kemCoins = true := by
      unfold kemSkFailsOn
      simp [hEncEq', hDec]
    simp only [hFail, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply]
    exact MeasureTheory.prob_le_one

/-- Core epoch-1 distinguishing-bias bound (`1 - 2 * δ_kem`) on `bhE2EModelExp` (reused by
`CliAttack`). -/
theorem bhE2EModelExp_epoch1_bias {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (ℓ qep : ℕ) (δ_dh δ_kem : ℝ≥0∞)
    (hWF : SignalPqxdh.WellFormedPrimitivesδ (modelPrims X W))
    (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (hGroupKem : SessionGroupAndKemOK ℓ W.C W.Q.K Dh encPt encT decT δ_dh)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 1 ≤ qep) :
    let P := modelPrims X W
    1 - 2 * δ_kem ≤
      𝒟[bhE2EModelExp P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT
          (epoch1TargetAdv S X W Dh encT ℓ hNid hNrecv hNsend)].boolBias :=
  one_sub_two_mul_le_boolBias _
    (bhE2EModelExp_epoch1_false_le S X W Dh encPt encT decT ℓ qep δ_dh δ_kem hWF hKem hGroupKem
      hNid hNrecv hNsend hℓpos hqep)

/-- `composedEpoch1Adv` satisfies `ModelAdversaryPerInstanceBounded` for any budget with
`3 ≤ b.q_total`, `3 ≤ b.q_on`, `1 ≤ qStart`, and `1 ≤ qs 0`. -/
theorem composedEpoch1Adv_bounded {Pt : Type}
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqTot : 3 ≤ b.q_total) (hqOn : 3 ≤ b.q_on) (hqStart : 1 ≤ qStart) (hqs0 : 1 ≤ qs 0) :
    ModelAdversaryPerInstanceBounded
      (composedEpoch1Adv S X W Dh encT ℓ hNid hNrecv hNsend) b qStart qs := by
  have hSendTot : 1 ≤ S.N_send_tot := by
    unfold SignalPqxdh.Setup.N_send_tot SignalPqxdh.Setup.N_send_no_opk_tot
    have hmul : 1 ≤ S.N_id * S.N_send_no_opk := Nat.mul_pos hNid hNsend
    omega
  have hSumQs : 1 ≤ ∑ k ∈ Finset.range qStart, qs k := by
    have hmem : 0 ∈ Finset.range qStart := Finset.mem_range.mpr hqStart
    exact hqs0.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hStep : ∀ (P_q : (composedSpec S ℓ (GhostState Bytes)).Domain → Prop) [DecidablePred P_q]
      (n1 n2 n3 n4 n5 : ℕ)
      (h1 : ¬ P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → n1 = 0)
      (h2 : ¬ P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → n2 = 0)
      (h3 : ∀ bnd, ¬ P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → n3 = 0)
      (h4 : ¬ P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → n4 = 0)
      (h5 : ¬ P_q (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩) → n5 = 0)
      (h1' : P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → 1 ≤ n1)
      (h2' : P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → 1 ≤ n2)
      (h3' : ∀ bnd, P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → 1 ≤ n3)
      (h4' : P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → 1 ≤ n4)
      (h5' : P_q (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩) → 1 ≤ n5),
      (composedEpoch1Adv S X W Dh encT ℓ hNid hNrecv hNsend).IsQueryBoundP P_q
        (n1 + n2 + n3 + n4 + n5) := by
    intro P_q _ n1 n2 n3 n4 n5 h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    unfold composedEpoch1Adv
    dsimp only
    rw [show n1 + n2 + n3 + n4 + n5 = n1 + (n2 + (n3 + (n4 + (n5 + 0)))) by omega]
    refine isQueryBoundP_step_add _ _ n1 _ h1 h1' fun r1 => ?_
    cases r1 with
    | initPrinResp _ _ =>
      dsimp only
      refine isQueryBoundP_step_add _ _ n2 _ h2 h2' fun r2 => ?_
      cases r2 with
      | bundleResp bnd =>
        dsimp only
        refine isQueryBoundP_step_add _ _ n3 _ (h3 bnd) (h3' bnd) fun r3 => ?_
        cases r3 with
        | hdrResp hdr =>
          dsimp only
          refine isQueryBoundP_step_add _ _ n4 _ h4 h4' fun r4 => ?_
          cases r4 with
          | none => simp
          | some idx =>
            cases idx with
            | succ _ => simp
            | zero =>
              refine isQueryBoundP_step_add _ _ n5 _ h5 h5' fun _ => by simp
        | _ => simp
      | _ => simp
    | _ => simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 1 0 0 (fun _ => rfl) (fun _ => rfl) (by simp) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp) (fun _ => rfl)
      (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 0 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (by simp)
      (by simp) (by simp) (by simp) (by simp) (fun _ => le_rfl)).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp) (fun _ => rfl)
      (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)).mono (by omega)
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact (hStep _ 0 0 0 0 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (fun _ => le_rfl)).mono (by omega)
    · have hne : (0 == k) = false := beq_false_of_ne (Ne.symm hk0)
      exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery]) (by simp [composedIsInstQuery])
        (by simp [composedIsInstQuery, hne])).mono (by omega)

/-- `composedEpoch1Adv` uses honest uniform SPQR send coins (`ModelHonestSendCoins`). -/
theorem composedEpoch1Adv_honest {Pt : Type}
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    ModelHonestSendCoins (composedEpoch1Adv S X W Dh encT ℓ hNid hNrecv hNsend) := by
  unfold ModelHonestSendCoins ComposedHonestSendCoins composedEpoch1Adv
  dsimp only
  rw [isQueryBoundP_direct_query_bind]
  refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r1 => ?_⟩
  cases r1 with
  | initPrinResp _ _ =>
    simp only [Nat.zero_sub, ite_self]
    rw [isQueryBoundP_direct_query_bind]
    refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r2 => ?_⟩
    cases r2 with
    | bundleResp _ =>
      simp only [Nat.zero_sub, ite_self]
      rw [isQueryBoundP_direct_query_bind]
      refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r3 => ?_⟩
      cases r3 with
      | hdrResp _ =>
        simp only [Nat.zero_sub, ite_self]
        rw [isQueryBoundP_direct_query_bind]
        refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r4 => ?_⟩
        cases r4 with
        | none => simp
        | some idx =>
          cases idx with
          | succ _ => simp
          | zero =>
            simp only [Nat.zero_sub, ite_self]
            rw [isQueryBoundP_direct_query_bind]
            exact ⟨Or.inl (by simp [composedChoosesCoins]), fun _ => by simp⟩
      | _ => simp
    | _ => simp
  | _ => simp

/-- **5-query linked epoch-1 unbounded-adversary attack on `ComposedAdvantage (modelIface ...)`**
at `P = modelPrims X W`: requires only `1 ≤ qep` and achieves distinguishing advantage at least
`1 - 2 * δ_kem` (zero `δ_dh` and zero `δ_spqr` loss). -/
theorem composed_unbounded_attack_epoch1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (ℓ qep : ℕ) (δ_dh δ_kem : ℝ≥0∞)
    (hWF : SignalPqxdh.WellFormedPrimitivesδ (modelPrims X W))
    (hKem : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (hGroupKem : SessionGroupAndKemOK ℓ W.C W.Q.K Dh encPt encT decT δ_dh)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (hℓpos : 0 < ℓ) (hqep : 1 ≤ qep)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqTot : 3 ≤ b.q_total) (hqOn : 3 ≤ b.q_on) (hqStart : 1 ≤ qStart) (hqs0 : 1 ≤ qs 0) :
    let P := modelPrims X W
    ∃ A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool,
      ModelAdversaryPerInstanceBounded A b qStart qs ∧
      ModelHonestSendCoins A ∧
      1 - 2 * δ_kem ≤
        ComposedAdvantage
          (modelIface (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT)
          A := by
  intro P
  refine ⟨composedEpoch1Adv S X W Dh encT ℓ hNid hNrecv hNsend,
    composedEpoch1Adv_bounded S X W Dh encT ℓ hNid hNrecv hNsend b qStart qs hqTot hqOn hqStart hqs0,
    composedEpoch1Adv_honest S X W Dh encT ℓ hNid hNrecv hNsend, ?_⟩
  unfold ComposedAdvantage
  rw [composedExp_modelIface_eq, modelAdvRun_composedEpoch1Adv]
  exact bhE2EModelExp_epoch1_bias S X W Dh encPt encT decT ℓ qep δ_dh δ_kem hWF hKem hGroupKem
    hNid hNrecv hNsend hℓpos hqep

end CryptoVerification.Tests.NonVacuity.UnboundedWins.ComposedAttack
