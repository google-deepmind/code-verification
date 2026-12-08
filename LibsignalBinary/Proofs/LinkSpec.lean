/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Crypto.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec

/-!
# Whole-Binary `AtomSep.ObjLink` Link Contract (`LibsignalBinary.Proofs.LinkSpec`)

Defines `LibsignalCliLinkedContract pl entryAddr` over `LibsignalCliFullPlacement` and the six
subsystem `SatisfiesModule` contracts (`Runtime`, `Wire`, `Crypto`, `Protocol`, `Spqr`, `Cli`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.LinkSpec

open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullContracts)
open LibsignalBinary.Proofs.Protocol.Spec (ProtocolSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.BundleSpec (SpqrFullContracts)
open LibsignalBinary.Proofs.Cli.Spec (CliSatisfiesModule)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)

/-- Composed multi-module `AtomSep.ObjLink` contract across all six `libsignal-cli` subsystems. -/
structure LibsignalCliLinkedContract (pl : LinkPlacement) (entryAddr : BitVec 64) : Prop where
  fullPlacement : LibsignalCliFullPlacement pl entryAddr
  runtime : RuntimeSatisfiesModule pl
  wire : WireSatisfiesModule pl
  crypto : CryptoSatisfiesModule pl
  cryptoFull : CryptoFullContracts pl
  protocol : ProtocolSatisfiesModule pl
  spqr : SpqrSatisfiesModule pl
  spqrFull : SpqrFullContracts pl
  cli : CliSatisfiesModule pl

end LibsignalBinary.Proofs.LinkSpec
