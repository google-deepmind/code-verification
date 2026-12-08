/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.LinkSpec
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Protocol.Top
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.Top

/-!
# Layout-Generic Multi-Subsystem Link Composition (`LibsignalBinary.Proofs.Link`)

Assembles `LibsignalCliLinkedContract pl entryAddr` (`0-sorry`) over any `LinkPlacement` `pl`
satisfying `LibsignalCliFullPlacement pl entryAddr` by composing the six subsystem `Top` proofs
(`Runtime`, `Wire`, `Crypto`, `Protocol`, `Spqr`, `Cli`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Link

open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.LinkSpec (LibsignalCliLinkedContract)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Wire.Top (wire_satisfies)
open LibsignalBinary.Proofs.Crypto.Top (crypto_satisfies crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.Top (protocol_satisfies)
open LibsignalBinary.Proofs.Spqr.Top (spqr_satisfies spqr_full_satisfies)
open LibsignalBinary.Proofs.Cli.Top (cli_satisfies)

/-- Layout-generic multi-subsystem composition theorem (`0-sorry`): assembles all six subsystem
`SatisfiesModule` contracts from `LibsignalCliFullPlacement pl entryAddr`. -/
theorem libsignalCli_linkedContract_holds {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr) :
    LibsignalCliLinkedContract pl entryAddr :=
  let hrt := runtime_satisfies hpl.runtime
  let hwire := wire_satisfies hpl.wire
  let hcrypto := crypto_satisfies hpl.crypto
  let hcryptoFull := crypto_full_satisfies hpl.cryptoFull
  let hproto := protocol_satisfies hpl.protocol
  let hspqr := spqr_satisfies hpl.spqr
  let hspqrFull := spqr_full_satisfies hpl.spqrFull
  let hcli := cli_satisfies hpl.cli hrt hwire hcrypto hproto hspqr
  { fullPlacement := hpl
    runtime := hrt
    wire := hwire
    crypto := hcrypto
    cryptoFull := hcryptoFull
    protocol := hproto
    spqr := hspqr
    spqrFull := hspqrFull
    cli := hcli }

end LibsignalBinary.Proofs.Link
