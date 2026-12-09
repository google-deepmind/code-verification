/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop

/-!
# SPQR `prost::Message::encoded_len` Machine & Framing Helpers (`Cli.SpqrSendEncodedLenDefs`)

Thin wrappers delegating shared hardware `CLZ`/varint, overflow-branch, and `Dfrac`-polymorphic
peek helpers for `Cli/SpqrSendStateEncode*.lean` to `LibsignalBinary.Proofs.Spqr.ProtoEncodedLen*`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails ptsToU64 Reaches)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen u32VarintFieldEncodedLen
  i32VarintFieldEncodedLen bytesFieldEncodedLen varintLen_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolynomialEncoderPBOwn PolynomialDecoderPBOwn)

export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  prostEncodedLenSpec prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 encLenRetPost
)

/-! ## 1. Hardware `CLZ`/Varint, Arithmetic, & Branch-Impossible Helpers -/

theorem ubfm_lsr6 (w : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then w >>> 6
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then w.sshiftRight 6
     else w >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 58 - 1)) = w >>> 6 := rfl

theorem hw_clz_lsr6_eq_varintLen (v : BitVec 64) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.hw_clz_lsr6_eq_varintLen v

theorem u32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.u32_field_nonzero h

theorem u32_maxjump_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 3#64 =
      BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.zeroExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]
  simp only [u32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem trunc32_sext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem i32_field_zero {v : BitVec 32}
    (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = true) :
    BitVec.ofNat 64 (i32VarintFieldEncodedLen v) = 0#64 := by
  rw [trunc32_sext64] at h; have hv : v = 0#32 := by simpa using h
  subst hv; rfl

theorem i32_field_nonzero {v : BitVec 32}
    (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  rw [trunc32_sext64] at h; have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.signExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]
  simp only [i32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bytes_field_zero {bs : List (BitVec 8)} (hlen : bs.length < 2 ^ 63)
    (h : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (bytesFieldEncodedLen bs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.bytes_field_zero hlen h

theorem bytes_field_nonzero {bs : List (BitVec 8)}
    (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 +
      1#64 = BitVec.ofNat 64 (bytesFieldEncodedLen bs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.bytes_field_nonzero h

theorem ofNat_add_comm_eq (a b : Nat) :
    BitVec.ofNat 64 b + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.ofNat_add_comm_eq a b

theorem ofNat_add_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.ofNat_add_eq a b

theorem epoch_body_step (inner : Nat) :
    BitVec.ofNat 64 inner +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 inner ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 inner ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner) + inner) := by
  rw [hw_clz_lsr6_eq_varintLen, ofNat_add_comm_eq]

theorem msg_wrap_eq (inner : Nat) :
    BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 inner) + inner) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.msg_wrap_eq inner

theorem cmn_one_ofNat_false {cap : Nat} (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 1#64 == 0#64) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.cmn_one_ofNat_false hcap h

theorem ofNat_pos_eq_zero_false {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.ofNat_pos_eq_zero_false hpos hlt h

theorem adds_ofNat_hs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : decide (18446744073709551616 ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.adds_ofNat_hs_false hfit h

theorem msg_wrap_ls_false {inner : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 inner) + inner < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64 ≤
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner))) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.msg_wrap_ls_false hfit h

theorem msg_wrap_hi_false {inner : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 inner) + inner < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) <
      BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64) = false) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.msg_wrap_hi_false hfit h

/-! ## 2. `Dfrac`-Polymorphic Peek Helpers -/

private theorem spqrByteVecSliceOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn =
      LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn := by
  funext block ptr dq vss
  induction vss generalizing ptr with
  | nil => rfl
  | cons v rest ih =>
    change (LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block ptr dq v ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn block (ptr + 24#64) dq rest) =
      (LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn block ptr dq v ∗
        LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn block (ptr + 24#64) dq rest)
    rw [ih]; rfl

private theorem polyEncoderPBOwn_eq :
    PolynomialEncoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn := by
  funext block ptr dq pb
  simp only [PolynomialEncoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.ProtoPolyEncoderOwn,
    LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

private theorem polyDecoderPBOwn_eq :
    PolynomialDecoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn := by
  funext block ptr dq pb
  simp only [PolynomialDecoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.ProtoPolyDecoderOwn,
    LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyDecoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

theorem reaches_peek_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.reaches_peek_byteVec p dq bs hperm hk

theorem reaches_peek_polyEncoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  rw [polyEncoderPBOwn_eq] at hperm hk
  exact LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.reaches_peek_polyEncoder p dq pb hperm hk

theorem reaches_peek_polyDecoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  rw [polyDecoderPBOwn_eq] at hperm hk
  exact LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.reaches_peek_polyDecoder p dq pb hperm hk

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
