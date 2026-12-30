/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import DY.Comparse
import all DY.Comparse

public section

theorem DY.Comparse.serialize_eq_1 :
    ∀ [DY.BytesFunctor] [DY.BytesLength]
      [DY.BytesFunctor.Has DY.Literal.SubF] [DY.BytesLength.Has DY.Literal.SubF.length]
      [DY.BytesFunctor.Has DY.Concat.SubF] [DY.BytesLength.Has DY.Concat.SubF.length] {a : Type}
      [DY.Comparse.ParseableSerializeable a] (x : a),
      DY.Comparse.serialize x = DY.Comparse.ParseableSerializeable.mf.serialize x :=
  @_root_.DY.Comparse.serialize.eq_1

theorem DY.Comparse.bytesLike_length
    [DY.BytesFunctor] [DY.BytesLength]
    [DY.BytesFunctor.Has DY.Literal.SubF] [DY.BytesLength.Has DY.Literal.SubF.length]
    [DY.BytesFunctor.Has DY.Concat.SubF] [DY.BytesLength.Has DY.Concat.SubF.length]
    (b : DY.Bytes) :
    Comparse.BytesLike.length b = b.length := by
  rfl

theorem DY.Comparse.bytesLike_empty
    [DY.BytesFunctor] [DY.BytesLength]
    [DY.BytesFunctor.Has DY.Literal.SubF] [DY.BytesLength.Has DY.Literal.SubF.length]
    [DY.BytesFunctor.Has DY.Concat.SubF] [DY.BytesLength.Has DY.Concat.SubF.length] :
    (Comparse.BytesLike.empty : DY.Bytes) = DY.Literal.literalToBytes ByteArray.empty := by
  rfl

theorem DY.Comparse.bytesLike_concat
    [DY.BytesFunctor] [DY.BytesLength]
    [DY.BytesFunctor.Has DY.Literal.SubF] [DY.BytesLength.Has DY.Literal.SubF.length]
    [DY.BytesFunctor.Has DY.Concat.SubF] [DY.BytesLength.Has DY.Concat.SubF.length]
    (a b : DY.Bytes) :
    Comparse.BytesLike.concat a b = DY.Concat.concat a b := by
  rfl

theorem DY.Comparse.bytesLike_fromByteArray
    [DY.BytesFunctor] [DY.BytesLength]
    [DY.BytesFunctor.Has DY.Literal.SubF] [DY.BytesLength.Has DY.Literal.SubF.length]
    [DY.BytesFunctor.Has DY.Concat.SubF] [DY.BytesLength.Has DY.Concat.SubF.length]
    (ba : ByteArray) :
    (Comparse.BytesLike.fromByteArray ba : DY.Bytes) = DY.Literal.literalToBytes ba := by
  rfl

end
