/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Shared `message::merge` Pure & Framing Lemmas (`ProtoMergeLoop`)

Reusable pure field-codec reduction lemmas (`mergeUint32`, `mergeUint64`, `mergeBool`,
`mergeRepeatedBytes`, `mergeOptMessage`), stack-offset error-buffer framing helpers (`errOff = 16`
and `errOff = 32`), and niche `None → Some default` initialization lemmas for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeLoop

open Arm64
open AtomSep (SepProp Dfrac Entails ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right
  ptsTo_append length_leBytes64)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint checkWireType mergeUint32 mergeUint64 mergeInt32 mergeBool
  mergeBytes mergeRepeatedBytes mergeMessage mergeOptMessage)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrNestedByteVecOwn SpqrByteVecSliceOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeMessage_suffix mergePhysNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le join_pts_8_8 join_pts_8_1_1
  uninit_8_eq uninit_8_8_eq uninit_9_1_eq)

/-! ## 1. Pure Field-Codec Reduction Lemmas -/

theorem checkWireType_varint_ok : checkWireType .varint .varint = .ok () := rfl
theorem mergeUint64_ne {wt : WireType} (bs : List (BitVec 8)) (h : wt ≠ .varint) :
    mergeUint64 wt bs = .error (.unexpectedWireType .varint wt) := by
  cases wt <;> first | exact absurd rfl h | rfl

theorem mergeUint64_err {bs : List (BitVec 8)} {e : DecodeErr} (h : decodeVarint bs = .error e) :
    mergeUint64 .varint bs = .error e := by
  simp only [mergeUint64, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeUint64_ok {bs rest' : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = .ok (v, rest')) :
    mergeUint64 .varint bs = .ok (v, rest') := by
  simp only [mergeUint64, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeInt32_ne {wt : WireType} (bs : List (BitVec 8)) (h : wt ≠ .varint) :
    mergeInt32 wt bs = .error (.unexpectedWireType .varint wt) := by
  cases wt <;> first | exact absurd rfl h | rfl

theorem mergeInt32_err {bs : List (BitVec 8)} {e : DecodeErr} (h : decodeVarint bs = .error e) :
    mergeInt32 .varint bs = .error e := by
  simp only [mergeInt32, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeInt32_ok {bs rest' : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = .ok (v, rest')) :
    mergeInt32 .varint bs = .ok (v.truncate 32, rest') := by
  simp only [mergeInt32, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeBool_ne {wt : WireType} (bs : List (BitVec 8)) (h : wt ≠ .varint) :
    mergeBool wt bs = .error (.unexpectedWireType .varint wt) := by
  cases wt <;> first | exact absurd rfl h | rfl

theorem mergeBool_err {bs : List (BitVec 8)} {e : DecodeErr} (h : decodeVarint bs = .error e) :
    mergeBool .varint bs = .error e := by
  simp only [mergeBool, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeBool_ok {bs rest' : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = .ok (v, rest')) :
    mergeBool .varint bs = .ok (v != 0#64, rest') := by
  simp only [mergeBool, checkWireType_varint_ok, Bind.bind, Except.bind, h]

theorem mergeBytes_ne {wt : WireType} (bs : List (BitVec 8)) (h : wt ≠ .lengthDelimited) :
    mergeBytes wt bs = .error (.unexpectedWireType .lengthDelimited wt) := by
  cases wt <;> first | exact absurd rfl h | rfl

theorem mergeRepeatedBytes_ne {wt : WireType} (vals : List (List (BitVec 8)))
    (bs : List (BitVec 8)) (h : wt ≠ .lengthDelimited) :
    mergeRepeatedBytes wt vals bs = .error (.unexpectedWireType .lengthDelimited wt) := by
  simp only [mergeRepeatedBytes, mergeBytes_ne bs h, Bind.bind, Except.bind]

theorem mergeRepeatedBytes_err (vals : List (List (BitVec 8))) {wt : WireType}
    {bs : List (BitVec 8)} {e : DecodeErr} (h : mergeBytes wt bs = .error e) :
    mergeRepeatedBytes wt vals bs = .error e := by
  simp only [mergeRepeatedBytes, h, Bind.bind, Except.bind]

theorem mergeRepeatedBytes_ok (vals : List (List (BitVec 8))) {wt : WireType}
    {bs b rest' : List (BitVec 8)} (h : mergeBytes wt bs = .ok (b, rest')) :
    mergeRepeatedBytes wt vals bs = .ok (vals ++ [b], rest') := by
  simp only [mergeRepeatedBytes, h, Bind.bind, Except.bind]

theorem mergeOptMessage_err {M : Type} [Inhabited M]
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {opt : Option M} {bs : List (BitVec 8)} {d : Nat} {e : DecodeErr}
    (h : mergeMessage mf wt (opt.getD default) bs d = .error e) :
    mergeOptMessage mf wt opt bs d = .error e := by
  simp only [mergeOptMessage, h, Bind.bind, Except.bind]

theorem mergeOptMessage_ok {M : Type} [Inhabited M]
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {opt : Option M} {bs rest' : List (BitVec 8)} {d : Nat} {m' : M}
    (h : mergeMessage mf wt (opt.getD default) bs d = .ok (m', rest')) :
    mergeOptMessage mf wt opt bs d = .ok (some m', rest') := by
  simp only [mergeOptMessage, h, Bind.bind, Except.bind]

theorem sub_len_bv {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) (hle : len.toNat ≤ n) :
    BitVec.ofNat 64 n - len = BitVec.ofNat 64 (n - len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le ((subs_hs_iff_le hn).mpr hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Shifted Error-Buffer (`sp + errOff`) Alignment & Framing Helpers -/

theorem spFrame_errOff (frame errOff : Nat) {sp : BitVec 64}
    (hsp0 : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat)
    (he48 : errOff + 48 ≤ frame := by decide)
    (hf16 : frame % 16 = 0 := by decide) (he16 : errOff % 16 = 0 := by decide) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 errOff).toNat % 16 = 0 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 errOff).toNat + 48 ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 errOff).toNat + 16 ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 errOff).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsp),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 errOff).toNat = sp.toNat - frame + errOff := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
