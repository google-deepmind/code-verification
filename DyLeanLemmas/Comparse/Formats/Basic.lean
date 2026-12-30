/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Comparse.Formats.Basic
import all Comparse.Formats.Basic

public section

theorem Comparse.NonExtensibleMessageFormat.unit_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (x : Unit) :
    (Comparse.NonExtensibleMessageFormat.unit (Bytes := Bytes)).serialize x = [] := by
  rfl

theorem Comparse.ExtensibleMessageFormat.bytes_serialize
    {Bytes : Type} [Comparse.BytesLike Bytes] (b : Bytes) :
    (Comparse.ExtensibleMessageFormat.bytes (Bytes := Bytes)).serialize b = b := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.toExtensible_serialize
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) (x : a) :
    mf.toExtensible.serialize x = Comparse.concatPrefixes (mf.serialize x) Comparse.BytesLike.empty := by
  rfl

theorem Comparse.ExtensibleMessageFormat.toNonExtensible_serialize
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.ExtensibleMessageFormat Bytes a) (len : Nat)
    (h : ∀ x, Comparse.BytesLike.length (mf.serialize x) = len) (x : a) :
    (mf.toNonExtensible len h).serialize x = [mf.serialize x] := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.sigma_serialize
    {Bytes a : Type} {b : a → Type} [Comparse.BytesLike Bytes]
    (mfa : Comparse.NonExtensibleMessageFormat Bytes a)
    (mfb : (x : a) → Comparse.NonExtensibleMessageFormat Bytes (b x))
    (x : Sigma b) :
    (Comparse.NonExtensibleMessageFormat.sigma mfa mfb).serialize x =
      mfa.serialize x.fst ++ (mfb x.fst).serialize x.snd := by
  rfl

theorem Comparse.ExtensibleMessageFormat.sigma_serialize
    {Bytes a : Type} {b : a → Type} [Comparse.BytesLike Bytes]
    (mfa : Comparse.NonExtensibleMessageFormat Bytes a)
    (mfb : (x : a) → Comparse.ExtensibleMessageFormat Bytes (b x))
    (x : Sigma b) :
    (Comparse.ExtensibleMessageFormat.sigma mfa mfb).serialize x =
      Comparse.concatPrefixes (mfa.serialize x.fst) ((mfb x.fst).serialize x.snd) := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.subsetIsomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) (f : a → Option b) (g : b → a) (x : b) :
    (Comparse.NonExtensibleMessageFormat.subsetIsomorphic mf f g).serialize x = mf.serialize (g x) := by
  rfl

theorem Comparse.ExtensibleMessageFormat.subsetIsomorphic_serialize
    {Bytes a b : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.ExtensibleMessageFormat Bytes a) (f : a → Option b) (g : b → a) (x : b) :
    (Comparse.ExtensibleMessageFormat.subsetIsomorphic mf f g).serialize x = mf.serialize (g x) := by
  rfl

theorem Comparse.ExtensibleMessageFormat.list_serialize_nil
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) [mf.ParseConsumes] :
    (Comparse.ExtensibleMessageFormat.list mf).serialize [] = Comparse.BytesLike.empty := by
  rfl

theorem Comparse.ExtensibleMessageFormat.list_serialize_cons
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) [mf.ParseConsumes]
    (h : a) (t : List a) :
    (Comparse.ExtensibleMessageFormat.list mf).serialize (h :: t) =
      Comparse.concatPrefixes (mf.serialize h) ((Comparse.ExtensibleMessageFormat.list mf).serialize t) := by
  rfl

theorem Comparse.NonExtensibleMessageFormat.listUntil_serialize
    {Bytes a : Type} [Comparse.BytesLike Bytes]
    (mf : Comparse.NonExtensibleMessageFormat Bytes a) [mf.ParseConsumes]
    (p : a → Prop) [DecidablePred p] (l : Comparse.ListUntil p) :
    (Comparse.NonExtensibleMessageFormat.listUntil mf p).serialize l =
      ((l.init.map Subtype.val).map mf.serialize).foldr (· ++ ·) (mf.serialize l.last.val) := by
  rfl

end
