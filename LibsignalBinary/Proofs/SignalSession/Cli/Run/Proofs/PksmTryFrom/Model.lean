/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PksmParse

/-!
# Total Parse Specification for `PreKeySignalMessage::try_from`

Re-exports the pure `PksmParse` definitions (`CryptoVerification.SignalSession`) under
`CryptoVerification.SignalSession.Cli.RunProofs.Pksm`, plus `tryFrom_serialized`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession.Cli.RunProofs.Pksm

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec

export CryptoVerification.SignalSession (
  emptyProto mergeProtoField decodeProtoLoop decodeProto kyberOk kyberPayloadOf pksmParse
)

theorem tryFrom_serialized {codec : SignalMessageProtoCodec} {bs : List (BitVec 8)}
    {i : SignalMessage} (hi : SignalMessage.tryFrom codec bs = .ok i) : i.serialized = bs := by
  unfold SignalMessage.tryFrom at hi
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hi
  split at hi; · cases hi
  split at hi; · cases hi
  split at hi; · cases hi
  split at hi
  · split at hi
    · split at hi
      · cases hi
      · split at hi
        · split at hi
          · injection hi with h
            subst h
            rfl
          · cases hi
        · cases hi
    · cases hi
  · cases hi

end CryptoVerification.SignalSession.Cli.RunProofs.Pksm
