/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import

/-!
# `P002` `IdentityKeyPair::try_from` Pure Protobuf Helper Lemmas (`Protocol.CoreVerify4a`)

Exports the pure wire-type, tag-truncation, and decode-error lemmas shared by
`Protocol.PoolAlloc4f4` and `Protocol.CoreVerify4` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4a

open CryptoVerification.LibsignalProtoCodec (WireType)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (tryFromIdentityKeyPair)

theorem wt_ofNat64_trunc8 (wt : WireType) :
    (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by
  cases wt <;> decide

theorem tag_ze64_trunc32 (tag32 : BitVec 32) :
    (BitVec.zeroExtend 64 tag32).truncate 32 = tag32 := by
  bv_omega

theorem idkp_err_of_decode_none {bs : List (BitVec 8)}
    (hnone : IdentityKeyPairStructure.decode bs = none) :
    tryFromIdentityKeyPair bs = .error .invalidProtobufEncoding := by
  simp [tryFromIdentityKeyPair, hnone]

end LibsignalBinary.Proofs.Protocol.CoreVerify4a
