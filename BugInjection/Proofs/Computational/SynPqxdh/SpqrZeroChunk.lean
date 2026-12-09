/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
import LibsignalBinary.Specifications.Wire.SpqrPreamble
import LibsignalBinary.Proofs.SpqrV1.InitFacts

/-!
# ML-KEM-768-Free SPQR V1 First-Chunk Receive Lemma (`SynPqxdh.SpqrZeroChunk`)

Proves that `LibsignalSpqrV1.recv` on any fresh `.b2a` initial SPQR state `spqrV1Init F K .b2a pqr0`
and the 37-byte zero-payload first header chunk `synPqMsg0 = [1, 1, 1, 1, 0] ++ 0^32` succeeds
deterministically (without invoking ML-KEM-768) and yields `some (spqrFirstMsgKey F pqr0)`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk

open CryptoGames.HMAC (keyToBytes32 toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.E2E (PEParams pqxdhSpqrSession)
open CryptoVerification.LibsignalSpqrV1

/-- 37-byte SPQR V1 first header chunk with index `0` and 32 zero payload bytes. -/
@[expose] def synPqMsg0 : Bytes :=
  [1#8, 1#8, 1#8, 1#8, 0#8] ++ List.replicate 32 0#8

theorem synPqMsg0_length : synPqMsg0.length = 37 := by decide

/-- Exact 32-byte SPQR chain message key derived for epoch `0`, counter `1` from `pqr0`. -/
@[expose] def spqrFirstMsgKey (F : ShaCompress) (pqr0 : BitVec 256) : Bytes :=
  let ak := keyToBytes32 pqr0
  let genr8r0 := spqrHkdfWith F (List.replicate 32 0#8) ak chainStartInfo 96
  let next0 := (genr8r0.drop 32).take 32
  let gNext := spqrHkdfWith F (List.replicate 32 0#8) next0
    (toBEBytes 4 1#32 ++ chainNextInfo) 64
  (gNext.drop 32).take 32

theorem spqrFirstMsgKey_length (F : ShaCompress) (pqr0 : BitVec 256) :
    (spqrFirstMsgKey F pqr0).length = 32 := by
  simp [spqrFirstMsgKey]

/-- Salt `Option (Vector (BitVec 8) 32)` returned by `spqr::recv` on `synPqMsg0`. -/
@[expose] def spqrFirstSalt (F : ShaCompress) (pqr0 : BitVec 256) :
    Option (List.Vector (BitVec 8) 32) :=
  some ⟨spqrFirstMsgKey F pqr0, spqrFirstMsgKey_length F pqr0⟩

private def initPd0 : PolynomialDecoder :=
  { ptsNeeded := 48#32, polys := 16#32, pts := List.replicate 16 [], isComplete := false }

private def initHdrDec0 : PolyDecoder :=
  { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false }

private def initPbB (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.noHeaderReceived {
      uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } }
      receivingHdr := some initPd0 }) }
    versionNegotiation := some {
      authKey := ak, direction := 1#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) : bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : Bytes} (h : bs.length = 32) :
    Proto.encodeBytesField tag bs =
      Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [Proto.encodeBytesField, isEmpty_false_32 h, Bool.false_eq_true, ↓reduceIte,
    Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_append :
    ∀ (xs ys : Bytes), Proto.takeExact xs.length (xs ++ ys) = .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [Proto.takeExact, takeExact_append xs ys, Bind.bind, Except.bind]

private theorem mergeBytes_32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    Proto.mergeBytes .lengthDelimited (0x20#8 :: (bs ++ after)) = .ok (bs, after) := by
  unfold Proto.mergeBytes Proto.checkWireType
  have hvar : Proto.decodeVarint (0x20#8 :: (bs ++ after)) = .ok (0x20#64, bs ++ after) := rfl
  rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_append bs after

private theorem decodeVarint_lt128 (b : BitVec 8) (rest : Bytes) (hb : b < 0x80#8) :
    Proto.decodeVarint (b :: rest) = .ok (b.zeroExtend 64, rest) := by
  have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) = b.zeroExtend 64 := by
    revert b hb; decide
  change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), rest) else _) = _
  simp only [hb, ↓reduceIte, hacc]

private theorem toNat_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  revert b; decide

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : Proto.mergeFieldsLoop mf b.toNat m sub d' = .ok m') :
    Proto.mergeMessage mf .lengthDelimited m (b :: (sub ++ after)) d = .ok (m', after) := by
  subst hd; unfold Proto.mergeMessage Proto.checkWireType
  have hwt : (Proto.WireType.lengthDelimited != Proto.WireType.lengthDelimited) = false := rfl
  simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [decodeVarint_lt128 b (sub ++ after) hb]; dsimp only
  rw [(toNat_zext64_8 b).trans hlen.symm, takeExact_append sub after]; dsimp only
  rw [hlen, hloop]

private theorem decode_encode_auth {rk mk : Bytes} (hrk : rk.length = 32) (hmk : mk.length = 32) :
    let raw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
    ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = raw ∧
      raw.length = 68 ∧
      Proto.mergeFieldsLoop ProtoAuthenticator.mergeField 68 default raw 96 =
        .ok { rootKey := rk, macKey := mk } := by
  intro raw; refine ⟨?_, by simp [raw, hrk, hmk], ?_⟩
  · have hk1 : Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hk2 : Proto.encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encodeBytesField_32 hrk, encodeBytesField_32 hmk,
      hk1, hk2, raw]
  · dsimp only [raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hrk]
    unfold Proto.mergeFieldsLoop
    have hk2 : Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes_32 hmk]; rfl

private theorem decode_encode_vnB {ak : Bytes} (hak : ak.length = 32) :
    let vn : VersionNegotiationPB :=
      { authKey := ak, direction := 1#32, minVersion := 1#32,
        chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    let raw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])
    VersionNegotiationPB.encodeRaw vn = raw ∧
      raw.length = 40 ∧
      Proto.mergeFieldsLoop VersionNegotiationPB.mergeField 40 default raw 99 = .ok vn := by
  intro vn raw; refine ⟨?_, by simp [raw, hak], ?_⟩
  · have hk1 : Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hdir : Proto.encodeInt32Field 2#32 1#32 = [0x10#8, 0x01#8] := rfl
    have htail : Proto.encodeInt32Field 3#32 1#32 ++
        Proto.encodeOptMessage ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail, vn, raw]
  · dsimp only [raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited),
          0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hak]
    rfl

private theorem decode_encode_pd0 :
    Proto.mergeFieldsLoop PolynomialDecoder.mergeField 36 default
      (PolynomialDecoder.encodeRaw initPd0) 97 = .ok initPd0 := rfl

private theorem decodeState_encodeState_initPbB (F : ShaCompress) (K : MlKem)
    (ak rk mk : Bytes) (hak : ak.length = 32) (hrk : rk.length = 32) (hmk : mk.length = 32) :
    decodeState (spqrDeps F K) ((spqrDeps F K).encodeState (initPbB ak rk mk)) =
      .ok (initPbB ak rk mk) ∧
    ((spqrDeps F K).encodeState (initPbB ak rk mk)).length = 158 := by
  obtain ⟨hAuthEnc, hAuthLen, hAuthLoop⟩ := decode_encode_auth hrk hmk
  obtain ⟨hVnEnc, hVnLen, hVnLoop⟩ := decode_encode_vnB hak
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.NoHeaderReceived.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.NoHeaderReceived.encodeRaw, Proto.encodeOptMessage,
      Proto.encodeMessage, hAuthEnc, hAuthLen, ucRaw, authRaw]; rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, authRaw, hrk, hmk]
  have hUcLoop : Proto.mergeFieldsLoop V1State.Unchunked.NoHeaderReceived.mergeField
      72 default ucRaw 97 = .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.NoHeaderReceived.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold Proto.mergeFieldsLoop
    have hk2 : Proto.decodeKey (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.NoHeaderReceived.mergeField,
      Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]; rfl
  let pdRaw := PolynomialDecoder.encodeRaw initPd0
  have hPdLen : pdRaw.length = 36 := rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))
  have hChkEnc : V1State.Chunked.NoHeaderReceived.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
        receivingHdr := some initPd0 } = chkRaw := by
    simp [V1State.Chunked.NoHeaderReceived.encodeRaw, Proto.encodeOptMessage,
      Proto.encodeMessage, hUcEnc, hUcLen, hPdLen, chkRaw, pdRaw]; rfl
  have hChkLen : chkRaw.length = 112 := by simp [chkRaw, hUcLen, hPdLen]
  have hChkLoop : Proto.mergeFieldsLoop V1State.Chunked.NoHeaderReceived.mergeField
      112 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 } := by
    dsimp only [chkRaw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey
        (0x0a#8 :: 0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))) := rfl
    have hdu : (default : V1State.Chunked.NoHeaderReceived).uc = none := rfl
    have hdh : (default : V1State.Chunked.NoHeaderReceived).receivingHdr = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.NoHeaderReceived.mergeField,
      Proto.mergeOptMessage, Option.getD]
    simp only [hdu, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.NoHeaderReceived.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } 0x48#8 ucRaw
      (0x12#8 :: 0x24#8 :: (pdRaw ++ [])) 98 97 rfl (by decide) hUcLen hUcLoop]
    dsimp only; unfold Proto.mergeFieldsLoop
    have hk2 : Proto.decodeKey (0x12#8 :: 0x24#8 :: (pdRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x24#8 :: (pdRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.NoHeaderReceived.mergeField,
      Proto.mergeOptMessage, Option.getD]
    simp only [hdh, show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 PolynomialDecoder.mergeField default
      initPd0 0x24#8 pdRaw [] 98 97 rfl (by decide) hPdLen decode_encode_pd0]; rfl
  let v1Raw := 0x32#8 :: 0x70#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 }) } = v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode, Proto.encodeMessage,
      hChkEnc, hChkLen, v1Raw]; rfl
  have hV1Len : v1Raw.length = 114 := by simp [v1Raw, hChkLen]
  have hV1Loop : Proto.mergeFieldsLoop V1State.mergeField 114 default v1Raw 99 =
      .ok { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 }) } := by
    dsimp only [v1Raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x32#8 :: 0x70#8 :: (chkRaw ++ [])) =
        .ok ((6#32, .lengthDelimited), 0x70#8 :: (chkRaw ++ [])) := rfl
    have hdi : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField,
      V1State.InnerState.merge]
    simp only [hdi, show ((6#32 : BitVec 32) ≥ 1#32 && (6#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (6#32 == (1#32 : BitVec 32)) = false from rfl,
      show (6#32 == (2#32 : BitVec 32)) = false from rfl,
      show (6#32 == (3#32 : BitVec 32)) = false from rfl,
      show (6#32 == (4#32 : BitVec 32)) = false from rfl,
      show (6#32 == (5#32 : BitVec 32)) = false from rfl,
      show (6#32 == (6#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.NoHeaderReceived.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
        receivingHdr := some initPd0 } 0x70#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]; rfl
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])
  let topRaw := 0x0a#8 :: 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps F K).encodeState (initPbB ak rk mk) = topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbB, Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, Proto.encodeOptMessage, PqRatchetState.Inner.encode,
      Proto.encodeMessage, hVnEnc, hVnLen, hV1Enc, hV1Len, topRaw, vnRaw]; rfl
  have hTopLen : topRaw.length = 158 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  refine ⟨?_, hTopLen⟩
  dsimp only [decodeState, spqrDeps, Proto.decodeState, PqRatchetState.decode,
    Proto.decodeTopLevelMessage, Proto.mergeTopLevelMessage, Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [topRaw]; unfold Proto.mergeFieldsLoop
  have hk1 : Proto.decodeKey (0x0a#8 :: 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited), 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))) := rfl
  have hdv : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdi : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    Proto.mergeOptMessage, Option.getD]
  simp only [hdv, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default
    { authKey := ak, direction := 1#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    0x28#8 vnRaw (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold Proto.mergeFieldsLoop
  have hk2 : Proto.decodeKey (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x72#8 :: (v1Raw ++ [])) := rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdi, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.noHeaderReceived
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
          receivingHdr := some initPd0 }) }
    0x72#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]; rfl

private theorem poly_zeroChunk_recv :
    ∃ dec1 : PolyDecoder,
      spqrPolyApi.add_chunk initHdrDec0
        { index := 0#16, data := List.Vector.replicate 32 0#8 } = .ok dec1 ∧
      spqrPolyApi.decoded_message dec1 = .ok none ∧
      50 ≤ (PolynomialDecoder.encodeRaw (spqrPolyApi.decoder_into_pb dec1)).length := by
  have h : (match spqrPolyApi.add_chunk initHdrDec0
      { index := 0#16, data := List.Vector.replicate 32 0#8 } with
      | .ok d => match spqrPolyApi.decoded_message d with
        | .ok none => decide (50 ≤ (PolynomialDecoder.encodeRaw (spqrPolyApi.decoder_into_pb d)).length)
        | _ => false
      | .error _ => false) = true := by decide
  cases ha : spqrPolyApi.add_chunk initHdrDec0
      { index := 0#16, data := List.Vector.replicate 32 0#8 } with
  | error e => rw [ha] at h; cases h
  | ok d =>
    rw [ha] at h
    dsimp only at h
    cases hd : spqrPolyApi.decoded_message d with
    | error e => rw [hd] at h; cases h
    | ok o =>
      rw [hd] at h
      cases o with
      | none => exact ⟨d, rfl, hd, of_decide_eq_true h⟩
      | some _ => cases h

private theorem length_encodeMessage_ge {M : Type} (enc : M → Bytes) (tag : BitVec 32) (m : M) :
    (enc m).length ≤ (Proto.encodeMessage enc tag m).length := by
  simp [Proto.encodeMessage]; omega

private theorem length_encodeBytesField_32 (tag : BitVec 32) {bs : Bytes} (h : bs.length = 32) :
    32 ≤ (Proto.encodeBytesField tag bs).length := by
  rw [encodeBytesField_32 h]; simp [h]

/-- `LibsignalSpqrV1.recv` on any fresh `.b2a` initial SPQR state and `synPqMsg0` succeeds without
invoking ML-KEM-768, returns `some (spqrFirstMsgKey F pqr0)`, and strictly increases the serialized
SPQR state length from `158` bytes to at least `200` bytes. -/
theorem spqrRecv_zeroChunk_with_len (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256) :
    ∃ stB1,
      recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .b2a pqr0) synPqMsg0 =
        .ok { state := stB1, key := some (spqrFirstMsgKey F pqr0) } ∧
      (spqrV1Init F K .b2a pqr0).length = 158 ∧
      200 ≤ stB1.length := by
  let ak := keyToBytes32 pqr0
  have hak : ak.length = 32 := rfl
  let auth0 := Authenticator.new F ak 1#64
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update, hkdfToVecUnchecked, hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update, hkdfToVecUnchecked, hkdfToSliceUnchecked]
  have hInitB : spqrV1Init F K .b2a pqr0 =
      (spqrDeps F K).encodeState (initPbB ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq F K .b2a pqr0
    rw [hinit]
    dsimp only [initialState, libsignalSpqrParams, libsignalChainParams,
      SpqrApiResult.ofPanic, Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
    have hInnerB : initInner (spqrDeps F K) .v1 .b2a ak =
        .ok (some { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey, macKey := auth0.macKey } }
            receivingHdr := some initPd0 }) }) := rfl
    rw [hInnerB] at hok
    dsimp only [Direction.toI32, Version.toI32, ChainParams.intoPb] at hok
    exact (Except.ok.inj hok).symm
  obtain ⟨hDecB, hInitLen⟩ := decodeState_encodeState_initPbB F K ak auth0.rootKey auth0.macKey hak hrk hmk
  obtain ⟨dec1, hAdd, hDecMsg, hDec1Len⟩ := poly_zeroChunk_recv
  have hPreamble : msgPreamble synPqMsg0 =
      .ok { version := 1#8, epoch := 1#64, index := 1#32,
            remaining := 1#8 :: 0#8 :: List.replicate 32 0#8 } := by
    change msg_preamble synPqMsg0 = _
    rw [msg_preamble_eq_msgPreamble?]
    have hm : CryptoVerification.LibsignalSpqr.msgPreamble? synPqMsg0 =
        some ⟨1#8, 1#64, 1#32, 1#8 :: 0#8 :: List.replicate 32 0#8⟩ := by decide
    rw [hm]; rfl
  let msg0 : (spqrDeps F K).MessageV1 :=
    { epoch := 1#64, payload := .hdr { index := 0#16, data := List.Vector.replicate 32 0#8 } }
  have hMsgDeser : (spqrDeps F K).msgDeserialize 1#64 (1#8 :: 0#8 :: List.replicate 32 0#8) =
      .ok msg0 := rfl
  let auth0A : (spqrAuthApi F).Authenticator := auth0
  let stB0 : (spqrDeps F K).States :=
    States.noHeaderReceived { uc := { epoch := 1#64, auth := auth0A }, receiving_hdr := initHdrDec0 }
  let stB0' : (spqrDeps F K).States :=
    States.noHeaderReceived { uc := { epoch := 1#64, auth := auth0A }, receiving_hdr := dec1 }
  have hFromPbB : (spqrDeps F K).statesFromPb
      { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey, macKey := auth0.macKey } }
            receivingHdr := some initPd0 }) } = .ok stB0 := rfl
  have hStatesRecv : (spqrDeps F K).statesRecv stB0 msg0 = .ok (none, stB0') := by
    dsimp only [stB0, stB0', msg0, spqrDeps, States.recv,
      Chunked.SendCt.NoHeaderReceived.epoch, Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk]
    simp only [show ¬ ((1#64 : BitVec 64) > 1#64) by decide,
      show ((1#64 : BitVec 64) != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, hAdd, StatesResult.ofPanic, hDecMsg]
  let genr8r0 := spqrHkdfWith F (List.replicate 32 0#8) ak chainStartInfo 96
  let next0 := (genr8r0.drop 32).take 32
  have hnext0_len : next0.length = 32 := by simp [next0, genr8r0]
  have hNextKey : ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next0 0#32 =
      .ok (let g := spqrHkdfWith F (List.replicate 32 0#8) next0
                      (toBEBytes 4 1#32 ++ chainNextInfo) 64
           (g.take 32, 1#32, (1#32, (g.drop 32).take 32))) := by
    simp [ChainEpochDirection.nextKeyInternal, hnext0_len]
  let gNext := spqrHkdfWith F (List.replicate 32 0#8) next0 (toBEBytes 4 1#32 ++ chainNextInfo) 64
  let ced1 : ChainEpochDirection :=
    { ctr := 1#32, next := gNext.take 32, prev := { data := [] } }
  have hKeyAdv : ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F)
      { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 {} =
      .ok { ctr := 0#32, next := next0, prev := KeyHistory.new } := by
    rw [ChainEpochDirection.keyAdvanceLoop]; dsimp only
    simp only [show ¬ ((0#32 : BitVec 32).toNat + 1 < (1#32 : BitVec 32).toNat) by decide,
      show ((0#32 : BitVec 32) == 0xffffffff#32) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte]
  have hCedRecvKey : (Chain.cedForDirection genr8r0 .a2b).key (spqrHkdfWith F) 1#32 {} =
      .ok (ced1, spqrFirstMsgKey F pqr0) := by
    dsimp only [Chain.cedForDirection, ChainEpochDirection.new, ChainEpochDirection.key]
    have hJump : ({} : ChainParamsPB).maxJumpOrDefault = 25000#32 := by decide
    have hOoo : ({} : ChainParamsPB).maxOooKeysOrDefault = 2000#32 := by decide
    have hGc : KeyHistory.new.gc 0#32 {} = .ok KeyHistory.new := rfl
    simp only [hJump, hOoo, show ¬ ((1#32 : BitVec 32) < 0#32) by decide,
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ¬ ((1#32 : BitVec 32) - 0#32 > 25000#32) by decide,
      show ¬ ((0#32 : BitVec 32).toNat + (2000#32 : BitVec 32).toNat ≥ 2 ^ 32) by decide,
      show ¬ ((1#32 : BitVec 32) > 0#32 + 2000#32) by decide, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure, ChainResult.ofPanic]
    rw [hKeyAdv]; dsimp only; rw [hGc]; dsimp only [KeyHistory.new]; rw [hNextKey]; rfl
  let chain0B : Chain :=
    { dir := .b2a, currentEpoch := 0#64, sendEpoch := 0#64,
      links := [{ send := Chain.cedForDirection genr8r0 .b2a
                  recv := Chain.cedForDirection genr8r0 .a2b }],
      nextRoot := genr8r0.take 32, params := {} }
  have hChainFromB : chainFrom (spqrHkdfWith F) none
      (some { authKey := ak, direction := 1#32, minVersion := 1#32, chainParams := some {} }) =
      .ok chain0B := rfl
  have hChainRecvKey : chain0B.recvKey (spqrHkdfWith F) (1#64 - 1#64) 1#32 =
      .ok ({ chain0B with links := [{ send := Chain.cedForDirection genr8r0 .b2a
                                      recv := ced1 }] },
           spqrFirstMsgKey F pqr0) := by
    have hep : chain0B.epochIdx (1#64 - 1#64) = .ok 0 := by
      dsimp only [Chain.epochIdx, chain0B, List.length_cons, List.length_nil]
      simp only [show ¬ ((1#64 - 1#64 : BitVec 64) > 0#64) by decide,
        show ¬ (BitVec.toNat (0#64 - (1#64 - 1#64 : BitVec 64)) ≥ 0 + 1) by decide, ↓reduceIte]; rfl
    dsimp only [Chain.recvKey]; rw [hep]
    dsimp only [chain0B, ChainResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [show (((1#64 - 1#64 : BitVec 64) == 0#64) && ((1#32 : BitVec 32) == 0#32)) = false
      from rfl, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]
    rw [hCedRecvKey]; rfl
  have hmk_ne : (spqrFirstMsgKey F pqr0).isEmpty = false := by
    have hlen := spqrFirstMsgKey_length F pqr0
    cases h : spqrFirstMsgKey F pqr0 with
    | nil => simp [h] at hlen
    | cons _ _ => rfl
  let stB1 : SerializedState :=
    (spqrDeps F K).encodeState
      { inner := some ((spqrDeps F K).statesIntoPb stB0')
        versionNegotiation := none
        chain := some ({ chain0B with links := [{ send := Chain.cedForDirection genr8r0 .b2a
                                                  recv := ced1 }] }.intoPb) }
  refine ⟨stB1, ?_, hInitB ▸ hInitLen, ?_⟩
  · rw [hInitB]
    dsimp only [recv, SpqrApiResult.ofError, SpqrApiResult.ofChainResult,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hPreamble]; dsimp only; rw [hDecB]
    dsimp only [initPbB, stateVersion, Version.toU8]
    simp only [show ¬ ((1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8) by decide,
      show (((1#8 : BitVec 8) != 1#8) && !true) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hMsgDeser]; dsimp only; rw [hFromPbB]; dsimp only; rw [hStatesRecv]; dsimp only
    simp only [show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hChainFromB]
    rw [hChainRecvKey]; dsimp only
    simp only [hmk_ne, Bool.false_eq_true, ↓reduceIte]
    rfl
  · dsimp only [stB1, spqrDeps, pbToPqRatchetState, Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, Proto.encodeOptMessage, PqRatchetState.Inner.encode,
      Option.map_some]
    rw [List.length_append, List.length_append]
    have hch : 96 ≤ (Proto.encodeMessage ChainPB.encodeRaw 2#32
        ({ chain0B with links := [{ send := Chain.cedForDirection genr8r0 .b2a
                                    recv := ced1 }] }.intoPb)).length := by
      refine Nat.le_trans ?_ (length_encodeMessage_ge ChainPB.encodeRaw 2#32 _)
      dsimp only [ChainPB.encodeRaw, Chain.intoPb, chain0B, Proto.encodeRepeatedMessage]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        List.append_nil, List.length_append]
      have hnr : 32 ≤ (Proto.encodeBytesField 4#32 (genr8r0.take 32)).length :=
        length_encodeBytesField_32 4#32 (by simp [genr8r0])
      let lk : ChainEpochPB :=
        { send := some (Chain.cedForDirection genr8r0 .b2a).intoPb, recv := some ced1.intoPb }
      have hlink : 64 ≤ (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 lk).length := by
        refine Nat.le_trans ?_ (length_encodeMessage_ge ChainEpochPB.encodeRaw 3#32 lk)
        dsimp only [lk, ChainEpochPB.encodeRaw, Proto.encodeOptMessage]
        rw [List.length_append]
        have hs : 32 ≤ (Proto.encodeMessage EpochDirectionPB.encodeRaw 1#32
            (Chain.cedForDirection genr8r0 .b2a).intoPb).length := by
          refine Nat.le_trans ?_ (length_encodeMessage_ge EpochDirectionPB.encodeRaw 1#32 _)
          dsimp only [EpochDirectionPB.encodeRaw, ChainEpochDirection.intoPb,
            Chain.cedForDirection, ChainEpochDirection.new]
          simp only [List.length_append]
          have h1 := length_encodeBytesField_32 2#32 (bs := (genr8r0.drop 64).take 32)
            (by simp [genr8r0])
          omega
        have hr : 32 ≤ (Proto.encodeMessage EpochDirectionPB.encodeRaw 2#32 ced1.intoPb).length := by
          refine Nat.le_trans ?_ (length_encodeMessage_ge EpochDirectionPB.encodeRaw 2#32 _)
          dsimp only [EpochDirectionPB.encodeRaw, ChainEpochDirection.intoPb, ced1]
          simp only [List.length_append]
          have h1 := length_encodeBytesField_32 2#32 (bs := gNext.take 32) (by simp [gNext])
          omega
        omega
      dsimp only [lk] at hlink; omega
    have hv1 : 114 ≤ (Proto.encodeMessage V1State.encodeRaw 3#32 (States.into_pb stB0')).length := by
      refine Nat.le_trans ?_ (length_encodeMessage_ge V1State.encodeRaw 3#32 _)
      dsimp only [V1State.encodeRaw, V1State.InnerState.encode, States.into_pb, stB0',
        Chunked.SendCt.NoHeaderReceived.into_pb, Unchunked.SendCt.NoHeaderReceived.into_pb]
      refine Nat.le_trans ?_ (length_encodeMessage_ge V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 _)
      dsimp only [V1State.Chunked.NoHeaderReceived.encodeRaw, Proto.encodeOptMessage]
      rw [List.length_append]
      have huc : 64 ≤ (Proto.encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32
          { epoch := 1#64, auth := some ((spqrAuthApi F).into_pb auth0A) }).length := by
        refine Nat.le_trans ?_ (length_encodeMessage_ge V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 _)
        dsimp only [V1State.Unchunked.NoHeaderReceived.encodeRaw, Proto.encodeOptMessage]
        rw [List.length_append]
        have ha : 64 ≤ (Proto.encodeMessage ProtoAuthenticator.encodeRaw 2#32
            ((spqrAuthApi F).into_pb auth0A)).length := by
          refine Nat.le_trans ?_ (length_encodeMessage_ge ProtoAuthenticator.encodeRaw 2#32 _)
          dsimp only [ProtoAuthenticator.encodeRaw, spqrAuthApi, Authenticator.intoPb, auth0A]
          rw [List.length_append]
          have h1 := length_encodeBytesField_32 1#32 hrk
          have h2 := length_encodeBytesField_32 2#32 hmk
          omega
        omega
      have hpd : 50 ≤ (Proto.encodeMessage PolynomialDecoder.encodeRaw 2#32
          (spqrPolyApi.decoder_into_pb dec1)).length :=
        Nat.le_trans hDec1Len (length_encodeMessage_ge PolynomialDecoder.encodeRaw 2#32 _)
      omega
    omega

/-- `LibsignalSpqrV1.recv` on any fresh `.b2a` initial SPQR state and `synPqMsg0` succeeds without
invoking ML-KEM-768 and returns `some (spqrFirstMsgKey F pqr0)`. -/
theorem spqrRecv_zeroChunk (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256) :
    ∃ stB1,
      recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .b2a pqr0) synPqMsg0 =
        .ok { state := stB1, key := some (spqrFirstMsgKey F pqr0) } := by
  obtain ⟨stB1, h, _, _⟩ := spqrRecv_zeroChunk_with_len F K pqr0
  exact ⟨stB1, h⟩

/-- Session-level corollary of `spqrRecv_zeroChunk_with_len` for `pqxdhSpqrSession`. -/
theorem pqxdhSpqr_recv_zeroChunk_with_len (W : PEParams) (pqr0 : BitVec 256) :
    ∃ stB1,
      (pqxdhSpqrSession W).recv ((pqxdhSpqrSession W).init .b2a pqr0) synPqMsg0 =
        .ok (stB1, spqrFirstSalt W.C.F pqr0) ∧
      (pqxdhSpqrSession W).recvPanics ((pqxdhSpqrSession W).init .b2a pqr0) synPqMsg0 = false ∧
      ((pqxdhSpqrSession W).init .b2a pqr0).length = 158 ∧
      200 ≤ stB1.length := by
  obtain ⟨stB1, hrecv, hlen0, hlen1⟩ := spqrRecv_zeroChunk_with_len W.C.F W.Q.K pqr0
  have hSalt : recvKeyToSalt? (some (spqrFirstMsgKey W.C.F pqr0)) =
      some (spqrFirstSalt W.C.F pqr0) := by
    have hms : messageKeyToSalt? (some (spqrFirstMsgKey W.C.F pqr0)) =
        some (spqrFirstSalt W.C.F pqr0) := by
      simp [messageKeyToSalt?, spqrFirstSalt, spqrFirstMsgKey_length]
    rw [recvKeyToSalt?_of_isSome (by rw [hms]; rfl), hms]
  refine ⟨stB1, ?_, ?_, hlen0, hlen1⟩
  · unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel]
    rw [hrecv]; dsimp only; rw [hSalt]
  · unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsB]
    rw [hrecv]

/-- Session-level corollary of `spqrRecv_zeroChunk` for `pqxdhSpqrSession`. -/
theorem pqxdhSpqr_recv_zeroChunk (W : PEParams) (pqr0 : BitVec 256) :
    ∃ stB1,
      (pqxdhSpqrSession W).recv ((pqxdhSpqrSession W).init .b2a pqr0) synPqMsg0 =
        .ok (stB1, spqrFirstSalt W.C.F pqr0) ∧
      (pqxdhSpqrSession W).recvPanics ((pqxdhSpqrSession W).init .b2a pqr0) synPqMsg0 = false := by
  obtain ⟨stB1, hrecv⟩ := spqrRecv_zeroChunk W.C.F W.Q.K pqr0
  have hSalt : recvKeyToSalt? (some (spqrFirstMsgKey W.C.F pqr0)) =
      some (spqrFirstSalt W.C.F pqr0) := by
    have hms : messageKeyToSalt? (some (spqrFirstMsgKey W.C.F pqr0)) =
        some (spqrFirstSalt W.C.F pqr0) := by
      simp [messageKeyToSalt?, spqrFirstSalt, spqrFirstMsgKey_length]
    rw [recvKeyToSalt?_of_isSome (by rw [hms]; rfl), hms]
  refine ⟨stB1, ?_, ?_⟩
  · unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel]
    rw [hrecv]; dsimp only; rw [hSalt]
  · unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsB]
    rw [hrecv]

end BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
