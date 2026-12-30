/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Comparse.Formats.Derived
import all Comparse.Formats.Derived
import DyLeanLemmas.Comparse.Formats.Basic

public section

theorem Comparse.NonExtensibleMessageFormat.isomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) (f : a → b) (g : b → a) (x : b) :
    (Comparse.NonExtensibleMessageFormat.isomorphic mf f g).serialize x = mf.serialize (g x) := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.triviallyIsomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) (f : a → b) (g : b → a)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (x : b) :
    (Comparse.NonExtensibleMessageFormat.triviallyIsomorphic mf f g hl hr).serialize x =
      mf.serialize (g x) := by
  rfl

theorem Comparse.ExtensibleMessageFormat.isomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.ExtensibleMessageFormat Bytes a) (f : a → b) (g : b → a) (x : b) :
    (Comparse.ExtensibleMessageFormat.isomorphic mf f g).serialize x = mf.serialize (g x) := by
  rfl

theorem Comparse.ExtensibleMessageFormat.triviallyIsomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.ExtensibleMessageFormat Bytes a) (f : a → b) (g : b → a)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (x : b) :
    (Comparse.ExtensibleMessageFormat.triviallyIsomorphic mf f g hl hr).serialize x =
      mf.serialize (g x) := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.subtype_serialize
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) (p : a → Prop) [DecidablePred p]
    (x : Subtype p) :
    (Comparse.NonExtensibleMessageFormat.subtype mf p).serialize x = mf.serialize x.val := by
  rfl

theorem Comparse.ExtensibleMessageFormat.subtype_serialize
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.ExtensibleMessageFormat Bytes a) (p : a → Prop) [DecidablePred p]
    (x : Subtype p) :
    (Comparse.ExtensibleMessageFormat.subtype mf p).serialize x = mf.serialize x.val := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.prod_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mfa : Comparse.NonExtensibleMessageFormat Bytes a)
    (mfb : Comparse.NonExtensibleMessageFormat Bytes b) (x : a × b) :
    (Comparse.NonExtensibleMessageFormat.prod mfa mfb).serialize x =
      mfa.serialize x.fst ++ mfb.serialize x.snd := by
  rfl

theorem Comparse.ExtensibleMessageFormat.prod_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mfa : Comparse.NonExtensibleMessageFormat Bytes a)
    (mfb : Comparse.ExtensibleMessageFormat Bytes b) (x : a × b) :
    (Comparse.ExtensibleMessageFormat.prod mfa mfb).serialize x =
      Comparse.concatPrefixes (mfa.serialize x.fst) (mfb.serialize x.snd) := by
  rfl

theorem Comparse.ExtensibleMessageFormat.byteArray_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (b : ByteArray) :
    (Comparse.ExtensibleMessageFormat.byteArray (Bytes := Bytes)).serialize b =
      Comparse.BytesLike.fromByteArray b := by
  rfl

theorem Comparse.ExtensibleMessageFormat.string_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (s : String) :
    (Comparse.ExtensibleMessageFormat.string (Bytes := Bytes)).serialize s =
      Comparse.BytesLike.fromByteArray s.toByteArray := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.fixedLengthBytes_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (len : Nat)
    (x : { b : Bytes // Comparse.BytesLike.length b = len }) :
    (Comparse.NonExtensibleMessageFormat.fixedLengthBytes len).serialize x = [x.val] := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.fixedLengthByteArray_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (len : Nat)
    (x : { b : ByteArray // b.size = len }) :
    (Comparse.NonExtensibleMessageFormat.fixedLengthByteArray (Bytes := Bytes) len).serialize x =
      [Comparse.BytesLike.fromByteArray x.val] := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.bool_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (b : Bool) :
    (Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b =
      [Comparse.BytesLike.fromByteArray (if b then ⟨#[1]⟩ else ⟨#[0]⟩)] := by
  unfold _root_.Comparse.NonExtensibleMessageFormat.bool
    _root_.Comparse.NonExtensibleMessageFormat.fin8
    _root_.Comparse.NonExtensibleMessageFormat.uint8
    _root_.Comparse.NonExtensibleMessageFormat.bitVec
    _root_.Comparse.NonExtensibleMessageFormat.fixedLengthByteArray
    _root_.Comparse.NonExtensibleMessageFormat.fixedLengthBytes
  simp only [Comparse.NonExtensibleMessageFormat.isomorphic_serialize,
    Comparse.NonExtensibleMessageFormat.subtype_serialize,
    Comparse.NonExtensibleMessageFormat.subsetIsomorphic_serialize,
    Comparse.ExtensibleMessageFormat.toNonExtensible_serialize,
    Comparse.ExtensibleMessageFormat.subtype_serialize,
    Comparse.ExtensibleMessageFormat.bytes_serialize]
  cases b <;> simp [Comparse.NonExtensibleMessageFormat.bool.g,
    Comparse.NonExtensibleMessageFormat.fin8.g,
    Comparse.NonExtensibleMessageFormat.bitVec.g,
    Comparse.NonExtensibleMessageFormat.fixedLengthByteArray.g,
    Comparse.natToLittleEndian]

theorem Comparse.NonExtensibleMessageFormat.uint32_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (x : UInt32) :
    (Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x =
      [Comparse.BytesLike.fromByteArray
        ⟨#[UInt8.ofNat (x.toNat % 256),
           UInt8.ofNat ((x.toNat / 256) % 256),
           UInt8.ofNat ((x.toNat / 256 / 256) % 256),
           UInt8.ofNat ((x.toNat / 256 / 256 / 256) % 256)]⟩] := by
  unfold _root_.Comparse.NonExtensibleMessageFormat.uint32
    _root_.Comparse.NonExtensibleMessageFormat.bitVec
    _root_.Comparse.NonExtensibleMessageFormat.fixedLengthByteArray
    _root_.Comparse.NonExtensibleMessageFormat.fixedLengthBytes
  simp only [Comparse.NonExtensibleMessageFormat.isomorphic_serialize,
    Comparse.NonExtensibleMessageFormat.subsetIsomorphic_serialize,
    Comparse.ExtensibleMessageFormat.toNonExtensible_serialize,
    Comparse.ExtensibleMessageFormat.subtype_serialize,
    Comparse.ExtensibleMessageFormat.bytes_serialize,
    Comparse.NonExtensibleMessageFormat.bitVec.g,
    Comparse.NonExtensibleMessageFormat.fixedLengthByteArray.g]
  simp only [UInt32.toNat_toBitVec]
  rw [Comparse.natToLittleEndian]; simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.reduceSub]
  rw [Comparse.natToLittleEndian]; simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.reduceSub]
  rw [Comparse.natToLittleEndian]; simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.reduceSub]
  rw [Comparse.natToLittleEndian]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.reduceSub]
  rw [Comparse.natToLittleEndian]; simp only [↓reduceIte]

theorem Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero
    {Bytes : Type} [Comparse.BytesLike Bytes] :
    (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize 0 =
      (Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ
    {Bytes : Type} [Comparse.BytesLike Bytes] (n : Nat) :
    (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (n + 1) =
      (Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++
        (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.slowBytes_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (b : Bytes) :
    (Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize b =
      (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize
        (Comparse.BytesLike.length b) ++ [b] := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.slowString_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (s : String) :
    (Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s =
      (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize s.utf8ByteSize ++
        [Comparse.BytesLike.fromByteArray s.toByteArray] := by
  rfl

end
